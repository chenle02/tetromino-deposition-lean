/-
Le Chen. Averaging bounded tests over an independent input. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.InvariantClosure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.UniformOn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ring

lemma independent_average {Ω D E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → D} {Y : Ω → E} {ν : Measure E} [IsProbabilityMeasure ν]
    (hx : Measurable X) (hy : HasLaw Y ν P) (hi : IndepFun X Y P)
    {f : D → E → ℝ} (mf : Measurable (Function.uncurry f))
    (hb : ∀ d e, 0 ≤ f d e ∧ f d e ≤ 1) :
    (∫ ω, f (X ω) (Y ω) ∂P) = ∫ d, ∫ e, f d e ∂ν ∂P.map X := by
  have hl := hi.hasLaw_prod (hasLaw_map (hx.aemeasurable (μ := P))) hy
  have hf : Integrable (Function.uncurry f) ((P.map X).prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' mf.aestronglyMeasurable ?_
    refine Eventually.of_forall ?_
    rintro ⟨d,e⟩
    change ‖f d e‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (hb d e).1]
    exact (hb d e).2
  exact (hl.integral_comp hf.aestronglyMeasurable).trans (integral_prod _ hf)

lemma uniform_average {D : Type} [MeasurableSpace D] [Fintype D] [Nonempty D]
    [MeasurableSingletonClass D] (f : D → ℝ) :
    (∫ i, f i ∂uniformOn Set.univ) = (∑ i, f i) / (Fintype.card D : ℝ) := by
  rw [integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast, smul_eq_mul, one_div_mul_eq_div]

end TetrominoDeposition.Ring
