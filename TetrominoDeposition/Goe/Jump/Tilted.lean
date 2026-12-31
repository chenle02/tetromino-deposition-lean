/-
Le Chen. The probability of an event for the path is controlled by the probability of the
event for the path plus a deterministic hat of height a and slope of order 1/a. Book, Chapter
18.
-/
module

public import TetrominoDeposition.Goe.Jump.Brownian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {B : S → ℝ → ℝ}
  [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
/-- The combination of increments is a centred normal variable. -/
lemma combo_gaussian (hB : TwoSidedMotion Q B) {n : ℕ} (w a b : Fin n → ℝ) :
    HasGaussianLaw (fun σ => ∑ i, w i * (B σ (b i) - B σ (a i))) Q := by
  classical
  let I : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i : Fin n) : a i ∈ I := by simp [I]
  have hb (i : Fin n) : b i ∈ I := by simp [I]
  have G : IsGaussianProcess (fun (_ : Unit) σ => ∑ i, w i * (B σ (b i) - B σ (a i))) Q :=
    (motion_gaussian hB).of_isGaussianProcess fun _ =>
      ⟨I, ∑ i, w i • (coord I (b i) (hb i) - coord I (a i) (ha i)), fun σ => by simp⟩
  exact G.hasGaussianLaw_eval ()

lemma combo_mean (hB : TwoSidedMotion Q B) {n : ℕ} (w a b : Fin n → ℝ) :
    ∫ σ, ∑ i, w i * (B σ (b i) - B σ (a i)) ∂Q = 0 := by
  have i (x : ℝ) : Integrable (fun σ => B σ x) Q := (value_memLp hB x).integrable one_le_two
  rw [integral_finsetSum (f := fun j σ => w j * (B σ (b j) - B σ (a j))) _
    fun j _ => ((i _).sub (i _)).const_mul _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul, integral_sub (i _) (i _), value_mean hB, value_mean hB]
  simp

omit [IsProbabilityMeasure Q] in
/-- The moment of order N + 1 of the density. -/
lemma density_moment {Y : S → ℝ} (gY : HasGaussianLaw Y Q) (h0 : ∫ σ, Y σ ∂Q = 0) {V : ℝ}
    (hV : variance Y Q ≤ V) (N : ℕ) :
    ∫⁻ σ, ENNReal.ofReal (Real.exp (Y σ - variance Y Q / 2) ^ (N + 1)) ∂Q ≤
      ENNReal.ofReal (Real.exp (N * (N + 1) / 2 * V)) := by
  set v := variance Y Q with hv
  have v0 : 0 ≤ v := variance_nonneg _ _
  have law : HasLaw Y (gaussianReal 0 v.toNNReal) Q := ⟨gY.aemeasurable, by
    rw [gY.map_eq_gaussianReal, h0]⟩
  have mg := mgf_gaussianReal law (N + 1)
  have int : Integrable (fun σ => Real.exp ((N + 1) * Y σ)) Q := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) (N + 1)
    rw [← law.map_eq] at this
    exact this.comp_aemeasurable law.aemeasurable
  have e (σ : S) : Real.exp (Y σ - v / 2) ^ (N + 1) =
      Real.exp (-((N + 1) / 2 * v)) * Real.exp ((N + 1) * Y σ) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (int.const_mul _)
    (.of_forall fun σ => by positivity), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  change Real.exp (-((N + 1) / 2 * v)) * mgf Y Q (N + 1) ≤ _
  rw [mg, ← Real.exp_add, Real.exp_le_exp, Real.coe_toNNReal _ v0]
  calc -((N + 1) / 2 * v) + (0 * (N + 1) + v * (N + 1 : ℝ) ^ 2 / 2) = N * (N + 1) / 2 * v := by
        ring
    _ ≤ _ := by gcongr

/-- **The tilt bound.** -/
theorem tilt_bound (hB : TwoSidedMotion Q B) {n : ℕ} (w a b : Fin n → ℝ) {V L : ℝ}
    (hV : variance (fun σ => ∑ i, w i * (B σ (b i) - B σ (a i))) Q ≤ V) (hL : 0 < L)
    (N : ℕ) {A A' : Set (ℝ → ℝ)} (mA' : MeasurableSet A')
    (h : ∀ σ, B σ ∈ A →
      (fun x => B σ x + ∑ i, w i * (|x - a i| + |b i| - |x - b i| - |a i|)) ∈ A') :
    Q.real {σ | B σ ∈ A} ≤ L * Q.real {σ | B σ ∈ A'} + Real.exp (N * (N + 1) / 2 * V) / L ^ N := by
  set Y : S → ℝ := fun σ => ∑ i, w i * (B σ (b i) - B σ (a i)) with hY
  have m := value_measurable hB
  have mY : Measurable Y := by fun_prop
  let D : S → ℝ := fun σ => Real.exp (Y σ - variance Y Q / 2)
  have D0 (σ) : 0 < D σ := Real.exp_pos _
  have mD : Measurable D := by fun_prop
  have mE : MeasurableSet {σ | B σ ∈ A'} := hB.measurable mA'
  have ms : Measurable fun σ x => B σ x + ∑ i, w i * (|x - a i| + |b i| - |x - b i| - |a i|) :=
    measurable_pi_iff.2 fun x => (m x).add_const _
  have sh := congrArg (fun μ : Measure (ℝ → ℝ) => μ A') (path_shift hB w a b)
  simp only at sh
  rw [Measure.map_apply hB.measurable mA', Measure.map_apply ms mA',
    withDensity_apply _ (hB.measurable mA')] at sh
  have pt (σ : S) : ENNReal.ofReal (D σ) ≤ ENNReal.ofReal L +
      ENNReal.ofReal (1 / L ^ N) * ENNReal.ofReal (D σ ^ (N + 1)) := by
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hL.le (by have := D0 σ; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (D σ) L with hd | hd
    · have : 0 ≤ 1 / L ^ N * D σ ^ (N + 1) := by have := D0 σ; positivity
      linarith
    · have : L ^ N ≤ D σ ^ N := pow_le_pow_left₀ hL.le hd N
      have : D σ ≤ 1 / L ^ N * D σ ^ (N + 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        calc D σ * L ^ N ≤ D σ * D σ ^ N := mul_le_mul_of_nonneg_left this (D0 σ).le
          _ = D σ ^ (N + 1) := by ring
      linarith
  have main : Q {σ | B σ ∈ A} ≤ ENNReal.ofReal L * Q {σ | B σ ∈ A'} +
      ENNReal.ofReal (1 / L ^ N) * ENNReal.ofReal (Real.exp (N * (N + 1) / 2 * V)) := by
    calc Q {σ | B σ ∈ A} ≤ ∫⁻ σ in {σ | B σ ∈ A'}, ENNReal.ofReal (D σ) ∂Q := by
          have sub : {σ | B σ ∈ A} ⊆ (fun σ x => B σ x +
              ∑ i, w i * (|x - a i| + |b i| - |x - b i| - |a i|)) ⁻¹' A' := h
          exact (measure_mono sub).trans sh.symm.le
      _ ≤ ∫⁻ σ in {σ | B σ ∈ A'}, (ENNReal.ofReal L +
            ENNReal.ofReal (1 / L ^ N) * ENNReal.ofReal (D σ ^ (N + 1))) ∂Q := lintegral_mono pt
      _ = ENNReal.ofReal L * Q {σ | B σ ∈ A'} + ENNReal.ofReal (1 / L ^ N) *
            ∫⁻ σ in {σ | B σ ∈ A'}, ENNReal.ofReal (D σ ^ (N + 1)) ∂Q := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
            lintegral_const_mul _ (by fun_prop)]
      _ ≤ _ := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans
            (density_moment (combo_gaussian hB w a b) (combo_mean hB w a b) hV N)
  have fin : ENNReal.ofReal L * Q {σ | B σ ∈ A'} +
      ENNReal.ofReal (1 / L ^ N) * ENNReal.ofReal (Real.exp (N * (N + 1) / 2 * V)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have := ENNReal.toReal_mono fin main
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), one_div_mul_eq_div] at this
  exact this

/-- The hat: 2 s d on [p, q], zero off [p - d, q + d], linear between. -/
def hat (p q d s x : ℝ) : ℝ := s * (|x - (p - d)| - |x - p| - |x - q| + |x - (q + d)|)

lemma hat_mid {p q d s x : ℝ} (hd : 0 ≤ d) (h1 : p ≤ x) (h2 : x ≤ q) :
    hat p q d s x = 2 * s * d := by
  rw [hat, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  ring

lemma hat_left {p q d s x : ℝ} (hd : 0 ≤ d) (hpq : p ≤ q) (h : x ≤ p - d) : hat p q d s x = 0 := by
  rw [hat, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  ring

lemma hat_right {p q d s x : ℝ} (hd : 0 ≤ d) (hpq : p ≤ q) (h : q + d ≤ x) :
    hat p q d s x = 0 := by
  rw [hat, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]
  ring

/-- **The hat bound.** Adding a hat of height 2 s d with s² d ≤ 16 costs a factor L and an error
of order L^(-N) for every N. -/
theorem hat_bound (hB : TwoSidedMotion Q B) {p q d s L : ℝ} (hd : 0 ≤ d) (hs : s ^ 2 * d ≤ 16)
    (hL : 0 < L) (N : ℕ) {A A' : Set (ℝ → ℝ)} (mA' : MeasurableSet A')
    (h : ∀ σ, B σ ∈ A → (fun x => B σ x + (hat p q d s x - hat p q d s 0)) ∈ A') :
    Q.real {σ | B σ ∈ A} ≤
      L * Q.real {σ | B σ ∈ A'} + Real.exp (N * (N + 1) / 2 * 128) / L ^ N := by
  refine tilt_bound hB (n := 2) ![s, -s] ![p - d, q] ![p, q + d] ?_ hL N mA' fun σ hσ => ?_
  · have m := value_memLp hB
    have e : (fun σ => ∑ i : Fin 2, (![s, -s] : Fin 2 → ℝ) i *
        (B σ ((![p, q + d] : Fin 2 → ℝ) i) - B σ ((![p - d, q] : Fin 2 → ℝ) i))) =
        (s • fun σ => B σ p - B σ (p - d)) + (-s) • fun σ => B σ (q + d) - B σ q := by
      ext σ
      simp [Fin.sum_univ_two]
    have m1 : MemLp (fun σ => B σ p - B σ (p - d)) 2 Q := (m _).sub (m _)
    have m2 : MemLp (fun σ => B σ (q + d) - B σ q) 2 Q := (m _).sub (m _)
    rw [e, variance_add (m1.const_smul s) (m2.const_smul (-s)), variance_smul,
      variance_smul, covariance_smul_left, covariance_smul_right, increment_variance hB,
      increment_variance hB]
    have c : |cov[fun σ => B σ p - B σ (p - d), fun σ => B σ (q + d) - B σ q; Q]| ≤ 2 * d := by
      rw [increment_cov hB]
      have h1 := abs_sub_abs_le_abs_sub (p - q) (p - d - q)
      have h2 := abs_sub_abs_le_abs_sub (p - d - (q + d)) (p - (q + d))
      have h3 := abs_sub_abs_le_abs_sub (p - d - q) (p - q)
      have h4 := abs_sub_abs_le_abs_sub (p - (q + d)) (p - d - (q + d))
      have x1 : p - q - (p - d - q) = d := by ring
      have x2 : p - d - (q + d) - (p - (q + d)) = -d := by ring
      have x3 : p - d - q - (p - q) = -d := by ring
      have x4 : p - (q + d) - (p - d - (q + d)) = d := by ring
      rw [x1, abs_of_nonneg hd] at h1
      rw [x2, abs_neg, abs_of_nonneg hd] at h2
      rw [x3, abs_neg, abs_of_nonneg hd] at h3
      rw [x4, abs_of_nonneg hd] at h4
      rw [abs_le]
      constructor <;> linarith
    have c' := abs_le.1 c
    have s0 : 0 ≤ s ^ 2 := sq_nonneg s
    have a1 : |p - (p - d)| = d := by rw [sub_sub_cancel, abs_of_nonneg hd]
    have a2 : |q + d - q| = d := by rw [add_sub_cancel_left, abs_of_nonneg hd]
    rw [a1, a2]
    nlinarith [mul_le_mul_of_nonneg_left c'.1 s0]
  · have := h σ hσ
    convert this using 2 with x
    simp only [hat, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, abs_neg]
    ring

end TetrominoDeposition.Goe.Jump
