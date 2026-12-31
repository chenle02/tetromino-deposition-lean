/-
Le Chen. T:width-classification. Book, Chapter 7. Mix the fixed-count width identity over the
independent Poisson count.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassificationTarget
public import TetrominoDeposition.Ring.RelaxationClosure
public import TetrominoDeposition.Ring.PoissonMoments

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Width

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring
open scoped NNReal

lemma mix {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Stream L} (ha : Admissible L μ) (hz : IID P (letterLaw L μ) Z)
    (hf : ∀ n : ℕ, (∫ z, widthSq (height z n) ∂streamLaw L μ) =
      (1 - 1 / (L : ℝ)) * ((n : ℝ) / L) * heightMoment μ 2)
    (t : Time) (N : Ω → ℕ) (mn : Measurable N) (hi : IndepFun N Z P)
    (ht : HasLaw N (poissonMeasure (L * t)) P) :
    (∫ ω, widthSq (height (Z ω) (N ω)) ∂P) =
      (1 - 1 / (L : ℝ)) * (t : ℝ) * heightMoment μ 2 := by
  have hs := statistics_height (wordDynamics ha.1) ha hz mn hi (poisson_memLp mn ht)
  have he := (independent_mean hz hi ht (F := fun p => widthSq (height p.2 p.1))
    (measurable_widthSq.comp (height_meas L)) hs.2.2.2.2.1).2
  have law : HasLaw (id : ℕ → ℕ) (poissonMeasure (L * t)) (poissonMeasure (L * t)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hm : (∫ n : ℕ, (n : ℝ) ∂poissonMeasure (L * t)) = (L : ℝ) * (t : ℝ) := by
    simpa only [id_eq, NNReal.coe_mul, NNReal.coe_natCast] using poisson_mean measurable_id law
  rw [he]
  simp only [hf]
  rw [integral_mul_const, integral_const_mul, integral_div, hm,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]

end TetrominoDeposition.FiniteRing.Width
