/-
One counting path, with no spatial indices, marks or height dynamics.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.CountingPath

/-- A single rate-one clock. Counts include the right endpoint of (s,t].
The path conditions hold simultaneously for every time and every horizon. -/
def OneClock : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ ∃ N : Ω → ℝ≥0 → ℕ,
      Measurable N ∧
      (∀ᵐ ω ∂P, N ω 0 = 0 ∧ Monotone (N ω) ∧ IsCadlag (N ω) ∧
        (∀ T, {t | 0 < t ∧ t ≤ T ∧ leftLim (N ω) t < N ω t}.Finite) ∧
        (∀ t, 0 < t → leftLim (N ω) t < N ω t → N ω t = leftLim (N ω) t + 1)) ∧
      HasIndepIncrements (fun t ω => N ω t) P ∧
      ∀ s t : ℝ≥0, s ≤ t →
        HasLaw (fun ω => N ω t - N ω s) (poissonMeasure (t - s)) P

end TetrominoDeposition.CountingPath
