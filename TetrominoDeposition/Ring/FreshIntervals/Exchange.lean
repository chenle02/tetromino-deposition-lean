/-
Le Chen. Resampling by swapping one coordinate of two independent vectors. Book L:rc-late,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FreshIntervals.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Intervals

/-- Pair the two vectors coordinatewise. Swap the selected pair, leave
each other pair fixed, then separate the two vectors again. -/
lemma swap_preserving {k : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Fin k → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin k) :
    MeasurePreserving (swapAt i) ((Measure.pi μ).prod (Measure.pi μ))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  let ν (j : Fin k) := (μ j).prod (μ j)
  let f (j : Fin k) : E × E → E × E := if j = i then Prod.swap else id
  have mf (j : Fin k) : MeasurePreserving (f j) (ν j) (ν j) := by
    by_cases h : j = i
    · simp only [f, ite_eq_left h]
      exact Measure.measurePreserving_swap
    · simp only [f, ite_eq_right h]
      exact MeasurePreserving.id _
  have h := measurePreserving_arrowProdEquivProdArrow E E (Fin k) μ μ
  have hp := h.comp ((measurePreserving_pi ν ν mf).comp h.symm)
  convert hp using 1
  funext p
  apply Prod.ext <;> funext j <;> by_cases hj : j = i <;>
    simp [swapAt, f, comp_def, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow, hj]

end TetrominoDeposition.Ring.Intervals
