/-
Le Chen. Squares of stationary and flat blocks on the same clocks. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.BlockCompareTarget
public import TetrominoDeposition.Cell.BlockCompareNorm
public import TetrominoDeposition.Cell.FixedVarianceSites
public import TetrominoDeposition.Cell.TwoProfiles.Means
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace BlockCompareProof

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The eighth moment after division by the scale of the moment. -/
lemma eighth_div {Y : Ω → ℝ} {C s : ℝ} (hs : 0 < s) (h : Moment P Y (8:ℕ) C s) :
    Integrable (fun ω => |Y ω / s| ^ 8) P ∧ (∫ ω, |Y ω / s| ^ 8 ∂P) ≤ C := by
  obtain ⟨-, hi, hle⟩ := h
  simp only [Real.rpow_natCast] at hi hle
  have e : (fun ω => |Y ω / s| ^ 8) = fun ω => |Y ω| ^ 8 / s ^ 8 := by
    funext ω; rw [abs_div, div_pow, abs_of_pos hs]
  rw [e]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (by positivity)]
  exact hle

/-- Bounds on single bonds sum to a bound on a normalized block. -/
lemma block_first {W : ℤ → Ω → ℝ} {b : ℝ} (l : ℕ) (hl : 1 ≤ l) (y : ℤ)
    (h : ∀ i, Integrable (fun ω => W (i+1) ω - W i ω) P ∧
      (∫ ω, |W (i+1) ω - W i ω| ∂P) ≤ b) :
    Integrable (fun ω => (W (y+l) ω - W y ω) / Real.sqrt l) P ∧
      (∫ ω, |(W (y+l) ω - W y ω) / Real.sqrt l| ∂P) ≤ Real.sqrt l * b := by
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have s0 := Real.sqrt_pos.mpr l0
  have e : ∀ ω, W (y+l) ω - W y ω =
      ∑ k ∈ Finset.range l, (W (y+k+1) ω - W (y+k) ω) := fun ω => by
    have := Finset.sum_range_sub (fun k : ℕ => W (y+k) ω) l
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at this
    exact this.symm
  have hi : Integrable (fun ω => W (y+l) ω - W y ω) P := by
    simp only [e]
    exact integrable_finsetSum _ fun k _ => (h (y+k)).1
  refine ⟨hi.div_const _, ?_⟩
  have h1 : (∫ ω, |W (y+l) ω - W y ω| ∂P) ≤ l * b := by
    calc _ ≤ ∫ ω, ∑ k ∈ Finset.range l, |W (y+k+1) ω - W (y+k) ω| ∂P := by
          refine integral_mono hi.abs (integrable_finsetSum _ fun k _ => (h (y+k)).1.abs) ?_
          intro ω
          change |W (y+l) ω - W y ω| ≤ _
          rw [e ω]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range l, ∫ ω, |W (y+k+1) ω - W (y+k) ω| ∂P :=
          integral_finsetSum _ fun k _ => (h (y+k)).1.abs
      _ ≤ ∑ _k ∈ Finset.range l, b := Finset.sum_le_sum fun k _ => (h (y+k)).2
      _ = l * b := by simp
  simp only [abs_div, abs_of_pos s0]
  rw [integral_div, div_le_iff₀ s0]
  refine h1.trans_eq ?_
  nth_rewrite 1 [← Real.mul_self_sqrt l0.le]
  ring

end BlockCompareProof

open BlockCompareProof

/-- The normalized squares differ by at most a constant times (√l / B(t))^(1/7) in second norm. -/
theorem blockCompare : BlockCompareSupply.{u} := by
  intro α ha B v₀ σ hB hgrad hσ hflat
  obtain ⟨C, t₀, hC, hgrad⟩ := hgrad
  obtain ⟨hprob, -, -, -, -, ⟨Kσ, hKσ⟩, hlaw⟩ := hσ
  obtain ⟨Kf, hKf⟩ := hflat
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hB.eventually_gt_atTop 0)
  set K₀ := max (Kσ 8) (max (Kf 8) 1) with hK₀
  have hk1 : Kσ 8 ≤ K₀ := le_max_left _ _
  have hk2 : Kf 8 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hk3 : 1 ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C ^ ((2:ℝ)/7) * (256 * K₀), max t₀ (max T 1), by positivity,
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro Ω _ P _ N M hm t ht l hl x j G H D
  have ht0 : t₀ ≤ (t:ℝ) := (le_max_left _ _).trans ht
  have hBt : 0 < B t := hT t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have ht1 : 1 ≤ (t:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have s0 := Real.sqrt_pos.mpr l0
  set y := x + (j:ℤ)*l with hy
  have mG : ∀ i, Measurable (fun p => G p i) := fun i =>
    TwoProfiles.prod_height_meas hm.1.1 hm.2.1 t i
  have mH : ∀ i, Measurable (fun p => H p i) := fun i =>
    (TwoProfiles.height_meas t i).comp (((hm.1.1.comp measurable_fst).prodMk
      (hm.2.1.comp measurable_fst)).prodMk (measurable_const (a := (0 : Profile ℝ))))
  let Z := fun p => Gaussian.increment l x j (G p)
  let F := fun p => Gaussian.increment l x j (H p)
  have mZ : Measurable Z := ((mG _).sub (mG _)).div_const _
  have mF : Measurable F := ((mH _).sub (mH _)).div_const _
  -- the stationary block
  have hZ : Integrable (fun p => |Z p| ^ 8) (P.prod σ) ∧ (∫ p, |Z p| ^ 8 ∂P.prod σ) ≤ K₀ := by
    obtain ⟨h1, h2⟩ := eighth_div s0 (hKσ 8 (by norm_num) y l hl)
    have hL := (hlaw Ω P N M hm t).1
    have mf : Measurable (fun X : Profile ℝ => |(id X (y+l) - id X y) / Real.sqrt l| ^ 8) := by
      simp only [id]; fun_prop
    have e : (fun p => |Z p| ^ 8) =
        (fun X : Profile ℝ => |(id X (y+l) - id X y) / Real.sqrt l| ^ 8) ∘
          fun p => Ages.repin (fun i => height (N p.1) (M p.1) t i p.2) := by
      funext p
      simp only [Z, G, Gaussian.increment, Ages.repin, Function.comp, id, ← hy,
        sub_sub_sub_cancel_right]
    rw [e]
    refine ⟨?_, ?_⟩
    · refine (integrable_map_measure mf.aestronglyMeasurable hL.aemeasurable).mp ?_
      rw [hL.map_eq]; exact h1
    · have := integral_map hL.aemeasurable (f := fun X : Profile ℝ =>
        |(id X (y+l) - id X y) / Real.sqrt l| ^ 8) mf.aestronglyMeasurable
      rw [hL.map_eq] at this
      exact (this.symm.trans_le h2).trans hk1
  -- the flat block
  have hF : Integrable (fun p => |F p| ^ 8) (P.prod σ) ∧ (∫ p, |F p| ^ 8 ∂P.prod σ) ≤ K₀ := by
    obtain ⟨h1, h2⟩ := eighth_div s0 (hKf Ω P N M hm t ht1 8 (by norm_num) y l hl)
    have he : (fun ω => |(scoreFromZero N (marks ∘ M) .output 0 (y+l) t ω -
        scoreFromZero N (marks ∘ M) .output 0 y t ω) / Real.sqrt l| ^ 8) =ᵐ[P]
        fun ω => |(height (N ω) (M ω) t (y+l) 0 - height (N ω) (M ω) t y 0) /
          Real.sqrt l| ^ 8 := by
      filter_upwards [FixedVariance.site_eq hm t (y+l), FixedVariance.site_eq hm t y] with ω a b
      rw [a, b]
    have i1 := h1.congr he
    refine ⟨i1.comp_fst σ, ?_⟩
    have := integral_fun_fst (μ := P) (ν := σ) fun ω =>
      |(height (N ω) (M ω) t (y+l) 0 - height (N ω) (M ω) t y 0) / Real.sqrt l| ^ 8
    rw [probReal_univ, one_smul] at this
    exact (this.trans_le ((integral_congr_ae he).symm.trans_le h2)).trans hk2
  -- the difference in first norm
  have hU := block_first (P := P.prod σ) (W := fun i p => G p i - H p i) (b := C / B t) l hl y
    fun i => by
      have h := hgrad Ω P N M hm t ht0 i
      have e : ∀ p : Ω × Profile ℝ, G p (i+1) - H p (i+1) - (G p i - H p i) =
          (G p (i+1) - G p i) - (H p (i+1) - H p i) := fun p => by ring
      simp only [e]
      exact h
  have eU : ∀ p, (G p (y+l) - H p (y+l) - (G p y - H p y)) / Real.sqrt l = Z p + -F p :=
    fun p => by simp only [Z, F, Gaussian.increment, ← hy]; ring
  simp only [eU] at hU
  have hF' : Integrable (fun p => |-F p| ^ 8) (P.prod σ) ∧
      (∫ p, |-F p| ^ 8 ∂P.prod σ) ≤ K₀ := by simpa only [abs_neg] using hF
  have hm8 := eighth_add mZ.aestronglyMeasurable mF.neg.aestronglyMeasurable
    hZ.1 hZ.2 hF'.1 hF'.2
  have hp8 := eighth_add mZ.aestronglyMeasurable mF.aestronglyMeasurable
    hZ.1 hZ.2 hF.1 hF.2
  have ha0 : 0 < Real.sqrt l * (C / B t) := by positivity
  have h := product_bound ha0 (show 1 ≤ 256 * K₀ by linarith)
    (mZ.add mF.neg).aestronglyMeasurable (mZ.add mF).aestronglyMeasurable
    hU.1 hU.2 hm8.1 hm8.2 hp8.1 hp8.2
  have eD : (fun p => (Z p + -F p) * (Z p + F p)) = D := by
    funext p; simp only [D, Z, F]; ring
  have eD' : ∀ p, (Z p + -F p) * (Z p + F p) = D p := fun p => congrFun eD p
  have h1 : MemLp D 2 (P.prod σ) := by rw [← eD]; exact h.1
  refine ⟨h1, ?_⟩
  have h2 := h.2
  simp only [Pi.add_apply, Pi.neg_apply, eD'] at h2
  refine h2.trans_eq ?_
  rw [show Real.sqrt l * (C / B t) = C * (Real.sqrt l / B t) by ring,
    Real.mul_rpow hC.le (by positivity)]
  ring

end TetrominoDeposition.Cell
