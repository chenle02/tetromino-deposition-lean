/-
Le Chen. The probability of winning against all the left offers. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.GumbelExponential
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Gaussian

namespace Gumbel

lemma one_offer {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) (z c : ℝ) :
    expMeasure 1 {v | z + -τ * Real.log v ≤ c + -τ * Real.log x} =
      ENNReal.ofReal (Real.exp (-(Real.exp ((z - c) / τ) * x))) := by
  have hp := mul_pos (Real.exp_pos ((z - c) / τ)) hx
  rw [← tail hp.le]
  apply measure_congr
  filter_upwards [positive] with v hv
  change z + -τ * Real.log v ≤ c + -τ * Real.log x ↔ Real.exp ((z - c) / τ) * x ≤ v
  rw [← Real.log_le_log_iff hp hv, Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp,
    ← le_sub_iff_add_le (a := (z - c) / τ), div_le_iff₀ hτ]
  constructor <;> intro h <;> linarith only [h]

lemma left_offers {I : Finset ℤ} (hI : I.Nonempty) {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x)
    (z : ℤ → ℝ) (c : ℝ) :
    Measure.infinitePi (fun _ : ℤ => expMeasure 1)
      {y | I.sup' hI (fun i => z i + -τ * Real.log (y i)) ≤ c + -τ * Real.log x} =
    ENNReal.ofReal (Real.exp (-((∑ i ∈ I, Real.exp ((z i - c) / τ)) * x))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have e : {y : ℤ → ℝ | I.sup' hI (fun i => z i + -τ * Real.log (y i)) ≤
        c + -τ * Real.log x} =
      (I : Set ℤ).pi (fun i => {v | z i + -τ * Real.log v ≤ c + -τ * Real.log x}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff, Set.mem_pi, Finset.mem_coe]
  have ms (i : ℤ) (_ : i ∈ I) :
      MeasurableSet {v | z i + -τ * Real.log v ≤ c + -τ * Real.log x} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [e, Measure.infinitePi_pi (fun _ : ℤ => expMeasure 1) ms]
  simp only [one_offer hτ hx]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib, Finset.sum_mul]

end Gumbel

/-- The same perturbations work simultaneously for every choice of offer levels. -/
theorem gumbel_win {I : Finset ℤ} (hI : I.Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    ∃ γ : Measure ((ℤ → ℝ) × ℝ), IsProbabilityMeasure γ ∧ ∀ (z : ℤ → ℝ) (c : ℝ),
      γ.real {g | (I.sup' hI (fun i => z i + g.1 i)) ≤ c + g.2} =
        Real.exp (c / τ) / ((∑ i ∈ I, Real.exp (z i / τ)) + Real.exp (c / τ)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let ν := Measure.infinitePi (fun _ : ℤ => expMeasure 1)
  let perturb : (ℤ → ℝ) × ℝ → (ℤ → ℝ) × ℝ :=
    fun p => (fun i => -τ * Real.log (p.1 i), -τ * Real.log p.2)
  have mp : Measurable perturb := by
    unfold perturb
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) ?_ <;> fun_prop
  refine ⟨(ν.prod (expMeasure 1)).map perturb, inferInstance, ?_⟩
  intro z c
  let W := {g : (ℤ → ℝ) × ℝ | I.sup' hI (fun i => z i + g.1 i) ≤ c + g.2}
  have mw : MeasurableSet W := by
    simp only [W, Finset.sup'_le_iff, Set.ofPred_forall]
    exact I.measurableSet_biInter fun i _ => measurableSet_le (by fun_prop) (by fun_prop)
  let a := ∑ i ∈ I, Real.exp ((z i - c) / τ)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hsec : ∀ᵐ x ∂expMeasure 1, ν ((fun y => (y, x)) ⁻¹' (perturb ⁻¹' W)) =
      ENNReal.ofReal (Real.exp (-(a * x))) := by
    filter_upwards [Gumbel.positive] with x hx
    exact Gumbel.left_offers hI hτ hx z c
  rw [measureReal_def, Measure.map_apply mp mw, Measure.prod_apply_symm (mp mw),
    lintegral_congr_ae hsec, Gumbel.laplace ha,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (add_nonneg zero_le_one ha))]
  have e : a = (∑ i ∈ I, Real.exp (z i / τ)) / Real.exp (c / τ) := by
    simp only [a, sub_div, Real.exp_sub, Finset.sum_div]
  rw [e, one_add_div (Real.exp_pos _).ne', inv_div, add_comm]

end TetrominoDeposition.Gaussian
