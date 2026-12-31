module

public import TetrominoDeposition.Ordered.Choose

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}

lemma split_failure [IsFiniteMeasure m] {E : Set Ω} (he : MeasurableSet E)
    (hu : MeasurableSet U) {f g : Ω → ℝ} (hf : Integrable f m) (hg : Integrable g m)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfg : ∀ x ∈ E, f x * g x = 1) (t : ℝ) :
    m.real E ≤ m.real Uᶜ + Real.exp (-t) * (∫ x, f x ∂m) +
      Real.exp t * ∫ x in U, g x ∂m := by
  have hi (x : Ω) : E.indicator (fun _ => (1 : ℝ)) x ≤
      Uᶜ.indicator (fun _ => (1 : ℝ)) x + Real.exp (-t) * f x +
        Real.exp t * U.indicator g x := by
    have hp := mul_nonneg (Real.exp_pos (-t)).le (hf0 x)
    have hq := mul_nonneg (Real.exp_pos t).le (hg0 x)
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.mpr hx)]
      by_cases hy : x ∈ E
      · rw [indicator_of_mem hy]
        have h1 : Real.exp (-t) * f x * (Real.exp t * g x) = 1 := by
          rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, hfg x hy, one_mul]
        by_cases h : 1 ≤ Real.exp (-t) * f x
        · linarith
        · have := mul_le_mul_of_nonneg_right (not_le.mp h).le hq
          linarith
      · rw [indicator_of_notMem hy]
        exact add_nonneg (add_nonneg le_rfl hp) hq
    · rw [indicator_of_notMem hx, indicator_of_mem (mem_compl hx)]
      by_cases hy : x ∈ E
      · rw [indicator_of_mem hy]
        linarith
      · rw [indicator_of_notMem hy]
        linarith
  have hi1 := (integrable_const (1 : ℝ) (μ := m)).indicator hu.compl
  have hi2 := hf.const_mul (Real.exp (-t))
  have hi3 := (hg.indicator hu).const_mul (Real.exp t)
  have hh := integral_mono ((integrable_const (1 : ℝ) (μ := m)).indicator he)
    ((hi1.add hi2).add hi3) hi
  rw [integral_indicator_const (1 : ℝ) he, smul_eq_mul, mul_one, integral_add' (hi1.add hi2) hi3,
    integral_add' hi1 hi2, integral_indicator_const (1 : ℝ) hu.compl, smul_eq_mul, mul_one, integral_const_mul,
    integral_const_mul, integral_indicator hu] at hh
  exact hh

lemma weighted_real {E : Set Ω} (he : MeasurableSet E)
    (hw : ∀ᵐ x ∂P, ∀ k, 0 ≤ (w x k).1 ∧ 0 ≤ (w x k).2)
    (hm : Integrable (mass w) P) :
    (weighted P w).real E = ∫ x in E, mass w x ∂P := by
  have hn : 0 ≤ᵐ[P.restrict E] mass w := by
    filter_upwards [ae_restrict_of_ae hw] with x hx
    exact mul_nonneg (add_nonneg (hx false).1 (hx false).2) (add_nonneg (hx true).1 (hx true).2)
  rw [measureReal_def, weighted, withDensity_apply _ he,
    integral_eq_lintegral_of_nonneg_ae hn hm.integrableOn.aestronglyMeasurable]

end TetrominoDeposition.Ordered
