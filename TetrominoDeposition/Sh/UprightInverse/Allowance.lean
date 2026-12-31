/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/Allowance.lean for the bar
with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Flat
public import TetrominoDeposition.Cell.FixedTestsSpatial
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ} {v B : ℝ} {s t : Time}

/-- The second norm of the flat height about sv. -/
def dev (P : Measure Ω) (N : Ω → Counts) (v : ℝ) (s : Time) : ℝ :=
  (eLpNorm (fun ω => flat (N ω) s 0 - s * v) 2 P).toReal

/-- D of the book, for the scale B and the horizon t. -/
def allow (P : Measure Ω) (N : Ω → Counts) (v B : ℝ) (t : Time) : ℝ :=
  B + ⨆ s : Iic t, dev P N v s

lemma dev_same {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : Ω' → Counts} (h : Clocks P N) (h' : Clocks Q N') (v : ℝ) (s : Time) :
    dev P N v s = dev Q N' v s := by
  have e := (same_clocks h h').comp ((flat_meas s 0).sub_const (s * v))
  exact congrArg ENNReal.toReal (e.eLpNorm_eq 2)

lemma allow_same {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : Ω' → Counts} (h : Clocks P N) (h' : Clocks Q N') (v B : ℝ) (t : Time) :
    allow P N v B t = allow Q N' v B t := by
  simp only [allow, dev_same h h']

lemma dev_mem (hM : AnchorMoments.{u}) (h : Clocks P N) (v : ℝ) (s : Time) :
    MemLp (fun ω => flat (N ω) s 0 - s * v) 2 P := by
  obtain ⟨C, -, H⟩ := flat_square hM s
  exact (H Ω P N h s le_rfl).1.sub (memLp_const _)

lemma dev_bdd (hM : AnchorMoments.{u}) (h : Clocks P N) (v : ℝ) (t : Time) :
    BddAbove (range fun s : Iic t => dev P N v s) := by
  obtain ⟨C, -, H⟩ := flat_square hM t
  refine ⟨C + t * |v|, ?_⟩
  rintro _ ⟨⟨s, hs⟩, rfl⟩
  obtain ⟨h₁, h₂⟩ := H Ω P N h s (NNReal.coe_le_coe.mpr hs)
  have hc : MemLp (fun _ : Ω => (s : ℝ) * v) 2 P := memLp_const _
  have he := eLpNorm_sub_le (f := fun ω => flat (N ω) s 0) (g := fun _ => (s : ℝ) * v)
    (μ := P) (p := 2) (by norm_num)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.eLpNorm_ne_top, hc.eLpNorm_ne_top⟩) he
  rw [ENNReal.toReal_add h₁.eLpNorm_ne_top hc.eLpNorm_ne_top] at hr
  have hk : (eLpNorm (fun _ : Ω => (s : ℝ) * v) 2 P).toReal ≤ t * |v| := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne P), measure_univ, ENNReal.one_rpow, mul_one,
      toReal_eNorm, Real.norm_eq_abs, abs_mul, abs_of_nonneg s.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hs) (abs_nonneg v)
  exact hr.trans (add_le_add h₂ hk)

lemma dev_le (hM : AnchorMoments.{u}) (h : Clocks P N) (v B : ℝ) (hst : s ≤ t) :
    dev P N v s ≤ allow P N v B t - B := by
  rw [allow, add_sub_cancel_left]
  exact le_ciSup (dev_bdd hM h v t) (⟨s, hst⟩ : Iic t)

lemma le_allow (P : Measure Ω) (N : Ω → Counts) (v B : ℝ) (t : Time) : B ≤ allow P N v B t :=
  le_add_of_nonneg_right (Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg)

lemma flat_int (hM : AnchorMoments.{u}) (h : Clocks P N) (s : Time) :
    Integrable (fun ω => flat (N ω) s 0) P := by
  obtain ⟨C, -, H⟩ := flat_square hM s
  exact (H Ω P N h s le_rfl).1.integrable (by norm_num)

/-- The first test. -/
lemma first_test (hM : AnchorMoments.{u}) (h : Clocks P N) (hB : 0 ≤ B) (hst : s ≤ t) :
    ∫ ω, |flat (N ω) s 0 - s * v| ∂P ≤ allow P N v B t :=
  (FixedTests.l1_le_l2 (dev_mem hM h v s)).trans ((dev_le hM h v B hst).trans (by linarith))

/-- The mean of the flat height is at most sv and at least sv − D. -/
lemma flat_mean (hS : SpeedData.{u} g) (h : Clocks P N) (s : Time) :
    ∫ ω, flat (N ω) s 0 ∂P ≤ s * g 0 := by
  rw [← integral_congr_ae (anchor_flat h s 0)]
  exact (hS.speed Ω P N h).2.2 s 0

lemma tilt_mean (hS : SpeedData.{u} g) (h : Clocks P N) (s : Time) (u : ℝ) :
    Integrable (fun ω => tilt (N ω) s u) P ∧ ∫ ω, tilt (N ω) s u ∂P ≤ s * g u := by
  have e := anchor_tilt h s u
  refine ⟨((hS.speed Ω P N h).2.1 s u 0).congr e, ?_⟩
  rw [← integral_congr_ae e]
  exact (hS.speed Ω P N h).2.2 s u

/-- The third test, by convexity and Markov. -/
lemma third_test (hS : SpeedData.{u} g) (h : Clocks P N) (t : Time) {l D H : ℝ} (hH : 0 < H)
    (hk : (t : ℝ) * (g l - g 0) ≤ D) (hi : Integrable (fun ω => flat (N ω) t 0) P)
    (hy : ∫ ω, |flat (N ω) t 0 - t * g 0| ∂P ≤ D) :
    P.real {ω | H < (tilt (N ω) t l - t * g 0) + (tilt (N ω) t (-l) - t * g 0)} ≤ 12 * D / H := by
  let X := fun ω => tilt (N ω) t l + tilt (N ω) t (-l) - 2 * flat (N ω) t 0
  let Y := fun ω => flat (N ω) t 0 - t * g 0
  obtain ⟨i₁, e₁⟩ := tilt_mean hS h t l
  obtain ⟨i₂, e₂⟩ := tilt_mean hS h t (-l)
  have iX : Integrable X P := (i₁.add i₂).sub (hi.const_mul 2)
  have iY : Integrable Y P := hi.sub (integrable_const _)
  have hX0 : 0 ≤ᵐ[P] X := by
    filter_upwards [good_ae h] with ω hn
    exact sub_nonneg.mpr (tilt_pair hn t l)
  have eY : ∫ ω, Y ω ∂P = ∫ ω, flat (N ω) t 0 ∂P - t * g 0 := by
    simp only [Y]
    rw [integral_sub hi (integrable_const _)]
    simp
  have hY1 : -(∫ ω, Y ω ∂P) ≤ D := by
    have := integral_mono iY.neg iY.abs (fun ω => neg_le_abs (Y ω))
    simp only [Pi.neg_apply, integral_neg] at this
    exact this.trans hy
  have eX : ∫ ω, X ω ∂P = ∫ ω, tilt (N ω) t l ∂P + ∫ ω, tilt (N ω) t (-l) ∂P -
      2 * ∫ ω, flat (N ω) t 0 ∂P := by
    have iA : Integrable (fun ω => tilt (N ω) t l + tilt (N ω) t (-l)) P := i₁.add i₂
    have iB : Integrable (fun ω => 2 * flat (N ω) t 0) P := hi.const_mul 2
    simp only [X]
    rw [integral_sub iA iB, integral_add i₁ i₂, integral_const_mul]
  have hmean : ∫ ω, X ω ∂P ≤ 4 * D := by
    rw [hS.even l] at e₂
    linarith
  have hsub : {ω | H < (tilt (N ω) t l - t * g 0) + (tilt (N ω) t (-l) - t * g 0)} ⊆
      {ω | H / 2 ≤ X ω} ∪ {ω | H / 4 ≤ |Y ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
    have := (abs_lt.1 hc.2).2
    simp only [X, Y] at hc this
    linarith
  have m₁ := mul_meas_ge_le_integral_of_nonneg hX0 iX (H / 2)
  have m₂ := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω =>
    abs_nonneg (Y ω)) iY.abs (H / 4)
  have hy' : ∫ ω, |Y ω| ∂P ≤ D := hy
  calc P.real _ ≤ P.real ({ω | H / 2 ≤ X ω} ∪ {ω | H / 4 ≤ |Y ω|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | H / 2 ≤ X ω} + P.real {ω | H / 4 ≤ |Y ω|} := measureReal_union_le _ _
    _ ≤ 12 * D / H := by
        rw [le_div_iff₀ hH]
        nlinarith

/-- The second test: the positive part over a box, by the oscillation. -/
lemma second_test (h : Clocks P N) (t : Time) {r A C : ℝ} (hr : 0 ≤ r)
    (h0 : MemLp (fun ω => flat (N ω) t 0 - t * v) 2 P)
    (hA : (eLpNorm (fun ω => flat (N ω) t 0 - t * v) 2 P).toReal ≤ A)
    (ho : Endgame.Moment P (fun ω => Gaussian.oscillation ⌈r⌉₊ 0 (flat (N ω) t)) 2 C
      (Real.sqrt ⌈r⌉₊)) :
    ∫ ω, UprightScales.rise (N ω) t r v ^ 2 ∂P ≤ 2 * A ^ 2 + 2 * C * ⌈r⌉₊ := by
  let Z := fun ω => flat (N ω) t 0 - t * v
  let O := fun ω => Gaussian.oscillation ⌈r⌉₊ 0 (flat (N ω) t)
  have iZ : Integrable (fun ω => Z ω ^ 2) P := h0.integrable_sq
  have iO : Integrable (fun ω => O ω ^ 2) P := by
    refine ho.2.1.congr (Eventually.of_forall fun ω => ?_)
    simp [O, sq_abs]
  have hsq : ∀ᵐ ω ∂P, UprightScales.rise (N ω) t r v ^ 2 ≤ 2 * Z ω ^ 2 + 2 * O ω ^ 2 := by
    filter_upwards [good_ae h] with ω hn
    have e : UprightScales.rise (N ω) t r v = (FixedTests.sites r).sup' (FixedTests.sites_nonempty hr)
        (fun i => max (flat (N ω) t i - t * v) 0) := by
      rw [Finset.sup'_eq_csSup_image, FixedTests.sites_coe, UprightScales.rise]
      simp only [score_flat hn]
    have hmem : (0 : ℤ) ∈ FixedTests.sites r := by
      simp [FixedTests.sites, Gaussian.radius, hr]
    have hp : 0 ≤ UprightScales.rise (N ω) t r v := by
      rw [e]
      exact (le_max_right _ 0).trans
        (Finset.le_sup' (fun i => max (flat (N ω) t i - t * v) 0) hmem)
    have hl : UprightScales.rise (N ω) t r v ≤ |Z ω| + O ω := by
      rw [e]
      exact FixedTests.testMax_le (flat (N ω) t) _ r hr
    have := pow_le_pow_left₀ hp hl 2
    nlinarith [sq_abs (Z ω), sq_nonneg (|Z ω| - O ω)]
  have hZ2 : ∫ ω, Z ω ^ 2 ∂P ≤ A ^ 2 := by
    have hn : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    rw [FixedTests.l2_eq h0] at hA
    rw [← Real.sq_sqrt hn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
  have hO2 : ∫ ω, O ω ^ 2 ∂P ≤ C * ⌈r⌉₊ := by
    have hh := ho.2.2
    have e : ∫ ω, |O ω| ^ (2 : ℝ) ∂P = ∫ ω, O ω ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp [sq_abs])
    rw [Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    exact e.symm.trans_le hh
  calc ∫ ω, UprightScales.rise (N ω) t r v ^ 2 ∂P ≤ ∫ ω, (2 * Z ω ^ 2 + 2 * O ω ^ 2) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
          ((iZ.const_mul 2).add (iO.const_mul 2)) hsq
    _ = 2 * ∫ ω, Z ω ^ 2 ∂P + 2 * ∫ ω, O ω ^ 2 ∂P := by
        rw [integral_add (iZ.const_mul 2) (iO.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * A ^ 2 + 2 * C * ⌈r⌉₊ := by nlinarith

/-- **The tests of E:sh-scales-8 at slope 1/B and height MD.** The factor M depends on the
prescribed probability only. -/
theorem tests_hold (hL : AnchorLayer.{u}) (hS : SpeedData.{u} g) {C : ℝ → ℝ}
    (hC : ∀ q, 1 ≤ q → 0 < C q) (hV : FlatBounds.{u} C) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ (t : Time) (B : ℝ), 0 < t → 1 ≤ B →
        (t : ℝ) * (g (1 / B) - g 0) = B →
        UprightScales.Tests.{u} (g 0) η t (M * allow P N (g 0) B t) (1 / B) := by
  have hM := hL.2.2.2.1
  obtain ⟨A, hA, hosc⟩ := flat_osc hC hV hL.2.2.2.2.1 (q := 2) (by norm_num)
  let M := max (12 / η) (2 * A + 4)
  have hM2 : 2 * A + 4 ≤ M := le_max_right _ _
  have hM12 : 12 / η ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  refine ⟨M, by linarith, ?_⟩
  intro Ω _ P _ N h t B ht hB hroot Ω' _ P' _ N' h'
  rw [allow_same h h']
  let D := allow P' N' (g 0) B t
  have hB0 : 0 < B := by linarith
  have hBD : B ≤ D := le_allow _ _ _ _ _
  have hD : 1 ≤ D := hB.trans hBD
  have hD0 : 0 < D := by linarith
  have hH : 0 < M * D := by positivity
  have hDM : D ≤ M * D := le_mul_of_one_le_left hD0.le (by linarith)
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · have e : (∫ ω, |Upright.field N' p 0 0 ω - (p : ℝ) * g 0| ∂P') =
        ∫ ω, |flat (N' ω) p 0 - p * g 0| ∂P' := integral_congr_ae (by
      filter_upwards [anchor_flat h' p 0] with ω hω
      rw [hω])
    rw [e]
    exact (first_test hM h' hB0.le hp).trans hDM
  · let r := M * D / (1 / B)
    have hr0 : 0 < r := by positivity
    have hr : r = M * D * B := by simp only [r, one_div, div_inv_eq_mul]
    have hn : 1 ≤ ⌈r⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hr0).ne'
    have hd : (eLpNorm (fun ω => flat (N' ω) t 0 - t * g 0) 2 P').toReal ≤ D :=
      (dev_le hM h' (g 0) B le_rfl).trans (by linarith)
    have hs := second_test h' t hr0.le (dev_mem hM h' (g 0) t) hd
      (hosc Ω' P' N' h' t ht _ hn 0)
    rw [Real.sqrt_le_left hH.le]
    refine hs.trans ?_
    have hc : (⌈r⌉₊ : ℝ) ≤ (M + 1) * D ^ 2 := by
      have h₁ := Nat.ceil_lt_add_one hr0.le
      have h₂ : r ≤ M * D ^ 2 := by
        rw [hr, pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hBD hH.le
      nlinarith
    have key : 2 + 2 * A * (M + 1) ≤ M ^ 2 := by nlinarith
    have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * A by positivity)
    have h₄ := mul_le_mul_of_nonneg_right key (sq_nonneg D)
    nlinarith
  · have hk : (t : ℝ) * (g (1 / B) - g 0) ≤ D := hroot.trans_le hBD
    have h₃ := third_test hS h' t hH hk (flat_int hM h' t) (first_test hM h' hB0.le le_rfl)
    have e : P'.real {ω | M * D < (Upright.field N' t (1 / B) 0 ω - t * g 0) +
          (Upright.field N' t (-(1 / B)) 0 ω - t * g 0)} =
        P'.real {ω | M * D < (tilt (N' ω) t (1 / B) - t * g 0) +
          (tilt (N' ω) t (-(1 / B)) - t * g 0)} := by
      apply measureReal_congr
      filter_upwards [anchor_tilt h' t (1 / B), anchor_tilt h' t (-(1 / B))] with ω h₁ h₂
      rw [h₁, h₂]
    change P'.real {ω | M * D < _} ≤ η
    rw [e]
    refine h₃.trans ?_
    rw [div_le_iff₀ hH]
    have : 12 ≤ η * M := by rw [div_le_iff₀ hη] at hM12; linarith
    nlinarith

end TetrominoDeposition.Sh.Upright.Inverse
