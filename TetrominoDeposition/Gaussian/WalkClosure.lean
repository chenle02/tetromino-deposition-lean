/-
Le Chen. Existence of the two-sided Gaussian walk pinned at zero. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.GaussIncrements
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- The product law of the full increment record suffices, on the
profile space itself, for both independence and the marginal laws. -/
lemma walk_of_steps {ν : Law} [IsProbabilityMeasure ν] {D : ℝ≥0}
    (hp : ∀ᵐ X ∂ν, X 0 = 0)
    (hs : HasLaw stepRecord (Measure.infinitePi fun _ : ℤ => gaussianReal 0 D) ν) :
    Walk ν D := by
  have hl (i : ℤ) : HasLaw (fun X : Profile ℝ => X (i+1) - X i) (gaussianReal 0 D) ν :=
    (measurePreserving_eval_infinitePi (fun _ : ℤ => gaussianReal 0 D) i).hasLaw.comp hs
  exact ⟨hp, (iIndepFun_iff_hasLaw_Pi_infinitePi hl hs.aemeasurable).mpr hs, hl⟩

/-- Map independent Gaussian steps to the two-sided partial sums. The
identity on step records holds also for the increment from −1 to 0. -/
theorem walkExists : WalkExists := by
  intro D _
  let Q : Law := Measure.infinitePi fun _ : ℤ => gaussianReal 0 D
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hν : IsProbabilityMeasure (Q.map pinSteps) :=
    (Measure.isProbabilityMeasure_map_iff pinSteps_meas.aemeasurable).mpr inferInstance
  have hs : HasLaw stepRecord Q (Q.map pinSteps) := by
    refine ⟨stepRecord_meas.aemeasurable, ?_⟩
    rw [Measure.map_map stepRecord_meas pinSteps_meas, stepRecord_pinSteps, Measure.map_id]
  refine ⟨Q.map pinSteps, hν, walk_of_steps (D := D) ?_ hs⟩
  have h0 : Measurable (fun X : Profile ℝ => X 0) := measurable_pi_apply 0
  have hm : MeasurableSet {X : Profile ℝ | X 0 = 0} := h0 (measurableSet_singleton 0)
  exact (ae_map_iff (μ := Q) (p := fun X : Profile ℝ => X 0 = 0)
    pinSteps_meas.aemeasurable hm).mpr (Eventually.of_forall pinSteps_zero)

end TetrominoDeposition.Gaussian
