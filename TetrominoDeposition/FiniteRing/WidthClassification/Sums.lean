/-
Le Chen. T:width-classification, moments of a sum of letter observables. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassificationTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing.Width

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

lemma sums (hz : IID P (letterLaw L μ) Z) (φ : Letter L → ℝ)
    (n : ℕ) {U : Ω → ℝ} (he : ∀ᵐ ω ∂P, U ω = ∑ i ∈ Finset.range n, φ (Z ω i)) :
    MemLp U 2 P ∧ (∫ ω, U ω ∂P) = n * ∫ a, φ a ∂letterLaw L μ ∧
      variance U P = n * ((∫ a, φ a ^ 2 ∂letterLaw L μ) - (∫ a, φ a ∂letterLaw L μ)^2) := by
  let X := fun (i : ℕ) (ω : Ω) => φ (Z ω i)
  have m := measurable_of_countable φ
  have hφ : MemLp φ 2 (letterLaw L μ) :=
    (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr Integrable.of_finite
  have hx (i : ℕ) : MemLp (X i) 2 P := (hz.2.2 i).memLp_comp hφ
  have hm (i : ℕ) : (∫ ω, X i ω ∂P) = ∫ a, φ a ∂letterLaw L μ :=
    (hz.2.2 i).integral_comp m.aestronglyMeasurable
  have hv (i : ℕ) : variance (X i) P =
      (∫ a, φ a ^ 2 ∂letterLaw L μ) - (∫ a, φ a ∂letterLaw L μ)^2 := by
    rw [variance_eq_sub (hx i),hm]
    simp only [Pi.pow_apply]
    exact congrArg (fun r => r - (∫ a, φ a ∂letterLaw L μ)^2)
      ((hz.2.2 i).integral_comp (m.pow_const 2).aestronglyMeasurable)
  have hs : U =ᵐ[P] ∑ i ∈ Finset.range n, X i := by
    filter_upwards [he] with ω hω
    simpa only [Finset.sum_apply] using hω
  refine ⟨(memLp_finsetSum' _ (fun i _ => hx i)).ae_eq hs.symm, ?_, ?_⟩
  · rw [integral_congr_ae he,integral_finsetSum (f := X) _ fun i _ => (hx i).integrable one_le_two]
    simp only [hm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · rw [variance_congr hs,IndepFun.variance_sum (fun i _ => hx i)]
    · simp only [hv,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    · exact fun _ _ _ _ hij => (hz.2.1.indepFun hij).comp m m

end TetrominoDeposition.FiniteRing.Width
