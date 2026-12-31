/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Cell.DepthClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {n : Counts} {ρ u v : ℝ} {w : Window} {x y z : ℤ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

lemma depth_bound (h : Clocks P N) (side : EndFixed) (w : Window) (z : ℤ) :
    DepthLaw P (fun ω => anchorSearch side (N ω) w z) (3 * (span w : ℝ)) := by
  have e := (twoSearches.2 Ω P N h).1 side {0} {-1,0,1} w.val.1 w.val.2 w.property z
  have hc : ((({0} : Finset ℤ).card : ℝ) * (({-1,0,1} : Finset ℤ).card : ℝ) *
      ((w.val.2 : ℝ) - w.val.1)) = 3 * (span w : ℝ) := by
    rw [show ({0} : Finset ℤ).card = 1 by decide,show ({-1,0,1} : Finset ℤ).card = 3 by decide,
      span,NNReal.coe_sub w.property]
    norm_num
  rw [hc] at e
  exact e

theorem anchorDepth.{v} : AnchorDepth.{v} := by
  refine ⟨?_,fun S _ P _ N h side w z => depth_bound h side w z⟩
  rintro ρ n w y cs x r ⟨⟨q,h⟩,-⟩ side
  exact route_search (cell_fit full) h side

lemma score_ae (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : Clocks P N) (z : ℤ) (w : Window)
    (side : EndFixed) (u : ℝ) : AEMeasurable (fun ω => score ρ (N ω) full z w side u) P := by
  have hm : Measurable fun ω => ((readField ρ (N ω) z w).2 side u : ℝ) :=
    ((readField_meas ρ).comp h.1).eval.eval.snd.eval.eval
  exact hm.aemeasurable.congr ((field_ae hρ h).mono fun ω e =>
    congrArg (fun F : AnchorField => (F z w).2 side u) e)

lemma pair_ae (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : Clocks P N) (w : Window) (x y : ℤ) :
    AEMeasurable (fun ω => pairValue ρ (N ω) w x y) P :=
  ((pairRead_meas ρ w x y).comp h.1).aemeasurable.congr
    ((search_event h).mono fun _ e => pairRead_eq hρ e.1)

/-- The score is nonnegative and at most 1 + |u| times the depth. -/
lemma score_range (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) :
    0 ≤ score ρ n full z w side u ∧
      score ρ n full z w side u ≤ (1+|u|) * extent (anchorSearch side n w z) := by
  obtain ⟨-,h0,h1,-⟩ := (scoreMaxima ρ hρ n hn full z w u).2 he side
  exact ⟨h0,h1⟩

lemma pair_range (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) :
    |pairValue ρ n w x y| ≤ 1 + (extent (anchorSearch .output n w y) : ℝ) := by
  have h0 := Nat.cast_nonneg (α := ℝ) (extent (anchorSearch .output n w y))
  by_cases h : 0 ≤ pairValue ρ n w x y
  · rw [abs_of_nonneg h]
    have hx : fan ρ n w y .output (x-y) = pairValue ρ n w x y := by
      simp [fan,EndFixed.start,EndFixed.finish]
    have hb := ((score_attained (z:=y) (side:=.output) (u:=0) hρ hn he).2 (x-y)
      (hx ▸ h)).2.2
    rw [hx] at hb
    exact hb.trans (le_add_of_nonneg_left zero_le_one)
  · have := pair_ge (n:=n) (w:=w) (x:=x) (y:=y) hρ
    rw [abs_of_neg (not_le.mp h)]
    linarith

/-- One constant bounds the norm of every count with the given exponential moment. -/
lemma depth_norm.{v} (p : ℝ≥0) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P] (D : S → ℕ),
      AEMeasurable D P → Integrable (fun ω => Real.exp (D ω)) P →
      (∫ ω, Real.exp (D ω) ∂P) ≤ A →
      MemLp (fun ω => 1 + (D ω : ℝ)) p P ∧
        eLpNorm (fun ω => 1 + (D ω : ℝ)) p P ≤ ENNReal.ofReal C := by
  let m := ⌈p⌉₊ + 1
  let C := max 1 (m.factorial * (Real.exp 1 * A))
  refine ⟨C,lt_of_lt_of_le one_pos (le_max_left _ _),fun S _ P _ D hD hi hA => ?_⟩
  have hpm : (p : ℝ≥0∞) ≤ (m : ℝ≥0) := by
    exact_mod_cast (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
  have hm : AEStronglyMeasurable (fun ω => 1 + (D ω : ℝ)) P :=
    ((measurable_of_countable fun k : ℕ => 1 + (k : ℝ)).comp_aemeasurable hD).aestronglyMeasurable
  have hm0 : (m : ℝ≥0) ≠ 0 := by positivity
  have hb : ∫⁻ ω, ‖1 + (D ω : ℝ)‖ₑ ^ ((m : ℝ≥0) : ℝ) ∂P ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (m.factorial * (Real.exp 1 * Real.exp (D ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        have h0 : (0:ℝ) ≤ 1 + D ω := by positivity
        rw [Real.eNorm_eq_ofReal h0,NNReal.coe_natCast,ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow h0,← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ h0 m)
      _ = ENNReal.ofReal (∫ ω, m.factorial * (Real.exp 1 * Real.exp (D ω)) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((hi.const_mul _).const_mul _)
          (ae_of_all _ fun _ => by positivity)).symm
      _ ≤ ENNReal.ofReal C := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul,integral_const_mul]
        exact le_trans (by gcongr) (le_max_right _ _)
  have hn : eLpNorm (fun ω => 1 + (D ω : ℝ)) (m : ℝ≥0) P ≤ ENNReal.ofReal C := by
    rw [eLpNorm_nnreal_eq_lintegral hm0 hm]
    refine (ENNReal.rpow_le_rpow hb (by positivity)).trans ?_
    refine (ENNReal.rpow_le_rpow_of_exponent_le ?_ (?_ : _ ≤ (1:ℝ))).trans_eq (ENNReal.rpow_one _)
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · rw [NNReal.coe_natCast]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
  have hq := (eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω => 1 + (D ω : ℝ)) (μ := P) hpm).trans hn
  exact ⟨memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (hq.trans_lt ENNReal.ofReal_lt_top),hq⟩

theorem anchorMoments.{v} : AnchorMoments.{v} := by
  constructor
  · intro p R
    obtain ⟨C,hC,hb⟩ := depth_norm.{v} p (Real.exp (Real.exp 1 * (3 * R)))
    refine ⟨C,hC,fun ρ hρ S _ P _ N h w hw => ?_⟩
    have hρ := unit_mem hρ
    have ev := search_event h
    have base (side : EndFixed) (z : ℤ) := by
      obtain ⟨-,hm,-,-,hexp⟩ := depth_bound h side w z
      obtain ⟨hi,he⟩ := hexp 1
      simp only [one_mul] at hi he
      exact hb S P _ hm hi (he.trans (Real.exp_le_exp.mpr (by gcongr)))
    have small {f : S → ℝ} {side z} {c : ℝ} (hc : 0 ≤ c) (hf : AEMeasurable f P)
        (hle : ∀ᵐ ω ∂P, |f ω| ≤ c * (1 + (extent (anchorSearch side (N ω) w z) : ℝ))) :
        MemLp f p P ∧ eLpNorm f p P ≤ ENNReal.ofReal (C * c) := by
      have hle' : ∀ᵐ ω ∂P, ‖f ω‖ ≤ c * ‖1 + (extent (anchorSearch side (N ω) w z) : ℝ)‖ :=
        hle.mono fun ω e => by
          rwa [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
      obtain ⟨hl,hn⟩ := base side z
      refine ⟨hl.of_le_mul hf.aestronglyMeasurable hle',?_⟩
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf.aestronglyMeasurable hle' p).trans ?_
      rw [mul_comm C,ENNReal.ofReal_mul hc]
      gcongr
    constructor
    · intro z side u
      refine small (side := side) (z := z) (by positivity) (score_ae hρ h z w side u) ?_
      filter_upwards [ev] with ω e
      obtain ⟨h0,h1⟩ := score_range (z:=z) (w:=w) (side:=side) (u:=u) hρ e.1 e.2
      rw [abs_of_nonneg h0]
      refine h1.trans ?_
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    · intro x y
      have := small (side := .output) (z := y) zero_le_one (pair_ae hρ h w x y) (by
        filter_upwards [ev] with ω e
        rw [one_mul]
        exact pair_range hρ e.1 e.2)
      rwa [mul_one] at this
  · intro ρ hρ S _ P _ N h w z side u θ hθ
    have hρ := unit_mem hρ
    obtain ⟨hi,he⟩ := (depth_bound h side w z).2.2.2.2 (θ*(1+|u|))
    have hle : ∀ᵐ ω ∂P, Real.exp (θ * score ρ (N ω) full z w side u) ≤
        Real.exp (θ*(1+|u|) * extent (anchorSearch side (N ω) w z)) := by
      filter_upwards [search_event h] with ω e
      rw [mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (score_range hρ e.1 e.2).2 hθ)
    have hm : AEStronglyMeasurable (fun ω => Real.exp (θ * score ρ (N ω) full z w side u)) P :=
      (((score_ae hρ h z w side u).const_mul θ).exp).aestronglyMeasurable
    have hI := hi.mono' hm (hle.mono fun ω e => by rwa [Real.norm_of_nonneg (Real.exp_nonneg _)])
    exact ⟨hI,(integral_mono_ae hI hi hle).trans he⟩

end TetrominoDeposition.Sh.Anchor
