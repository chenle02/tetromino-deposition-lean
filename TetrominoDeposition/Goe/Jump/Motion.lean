/-
Le Chen. The law of the two-sided motion is unique, and the motion keeps its law under
translation of space and under the change of sign.
-/
module

public import TetrominoDeposition.Goe.Jump.Brownian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {S S' : Type} [MeasurableSpace S] [MeasurableSpace S'] {Q : Measure S} {Q' : Measure S'}
  {B : S → ℝ → ℝ} {B' : S' → ℝ → ℝ} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']

lemma motion_char (hB : TwoSidedMotion Q B) (I : Finset ℝ) (L : StrongDual ℝ (I → ℝ)) :
    charFunDual (Q.map fun σ => I.restrict (B σ)) L = Complex.exp
      (-((∑ i : I, ∑ j : I, L (Pi.single i 1) * (L (Pi.single j 1) *
        (|(i : ℝ)| + |(j : ℝ)| - |(i : ℝ) - j|)) : ℝ) : ℂ) / 2) := by
  classical
  have m := value_memLp hB
  have g : HasGaussianLaw (fun σ => I.restrict (B σ)) Q := (motion_gaussian hB).hasGaussianLaw I
  have e (σ : S) : L (I.restrict (B σ)) = ∑ i : I, L (Pi.single i 1) * B σ i := by
    have h : I.restrict (B σ) = ∑ i : I, B σ i • (Pi.single i (1 : ℝ) : I → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have int (x : ℝ) : Integrable (fun σ => B σ x) Q := (m x).integrable one_le_two
  have mean : ∫ σ, L (I.restrict (B σ)) ∂Q = 0 := by
    simp only [e]
    rw [integral_finsetSum (f := fun (i : I) σ => L (Pi.single i 1) * B σ i) _
      fun i _ => (int i).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, value_mean hB, mul_zero]
  have var : variance (fun σ => L (I.restrict (B σ))) Q = ∑ i : I, ∑ j : I,
      L (Pi.single i 1) * (L (Pi.single j 1) * (|(i : ℝ)| + |(j : ℝ)| - |(i : ℝ) - j|)) := by
    have f : (fun σ => L (I.restrict (B σ))) =
        ∑ i : I, fun σ => L (Pi.single i 1) * B σ i := by ext σ; simp [e]
    rw [f, variance_sum fun i : I => (m i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, value_cov hB]
  have c := g.charFunDual_map_eq_fun L
  rw [mean, var] at c
  rw [c]
  congr 1
  push_cast
  ring

/-- **The law of the motion is unique.** -/
theorem motion_unique (hB : TwoSidedMotion Q B) (hB' : TwoSidedMotion Q' B') :
    IdentDistrib B B' Q Q' := by
  refine ⟨hB.measurable.aemeasurable, hB'.measurable.aemeasurable, ?_⟩
  have p : IsProbabilityMeasure (Q.map B) := inferInstance
  have p' : IsProbabilityMeasure (Q'.map B') := inferInstance
  have r (I : Finset ℝ) : (Q.map B).map I.restrict = (Q'.map B').map I.restrict := by
    rw [Measure.map_map (Finset.measurable_restrict I) hB.measurable,
      Measure.map_map (Finset.measurable_restrict I) hB'.measurable]
    refine Measure.ext_of_charFunDual ?_
    ext L
    exact (motion_char hB I L).trans (motion_char hB' I L).symm
  have fin (I : Finset ℝ) : IsFiniteMeasure ((Q'.map B').map I.restrict) := inferInstance
  exact IsProjectiveLimit.unique (P := fun I : Finset ℝ => (Q'.map B').map I.restrict) r
    fun _ => rfl

omit [IsProbabilityMeasure Q] in
/-- Translation of space. -/
theorem motion_shift (hB : TwoSidedMotion Q B) (c : ℝ) :
    TwoSidedMotion Q fun σ x => B σ (x + c) - B σ c where
  measurable := measurable_pi_iff.2 fun x =>
    (value_measurable hB _).sub (value_measurable hB _)
  continuous σ := ((hB.continuous σ).comp (continuous_id.add continuous_const)).sub
    continuous_const
  pinned σ := by simp
  independent n t ht := by
    have := hB.independent n (fun i => t i + c) fun i j h => by have := ht h; linarith
    simpa using this
  gaussian x y h := by
    have := hB.gaussian (x + c) (y + c) (by linarith)
    simpa using this

omit [IsProbabilityMeasure Q] in
/-- Change of sign. -/
theorem motion_neg (hB : TwoSidedMotion Q B) : TwoSidedMotion Q fun σ x => -B σ x where
  measurable := measurable_pi_iff.2 fun x => (value_measurable hB _).neg
  continuous σ := (hB.continuous σ).neg
  pinned σ := by simp [hB.pinned]
  independent n t ht := by
    have := (hB.independent n t ht).comp (fun _ x => -x) fun _ => measurable_neg
    convert this using 2 with i
    ext σ
    simp only [comp_apply]
    ring
  gaussian x y h := by
    have g := hB.gaussian x y h
    refine ⟨g.aemeasurable.neg.congr (.of_forall fun σ => by simp only [Pi.neg_apply]; ring), ?_⟩
    have e : (fun σ => -B σ y - -B σ x) = (fun t : ℝ => -t) ∘ fun σ => B σ y - B σ x := by
      ext σ; simp only [comp_apply]; ring
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) g.aemeasurable, g.map_eq,
      gaussianReal_map_neg, neg_zero]

end TetrominoDeposition.Goe.Jump
