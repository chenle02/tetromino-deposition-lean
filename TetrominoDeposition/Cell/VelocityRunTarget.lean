/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.FreshTrackingTarget
public import TetrominoDeposition.Cell.ExitStepTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Failure to reach y from x over (0,t] with at least c reward.
This includes the case in which there is no route at all. -/
def missedLink {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits) (t : Time)
    (x y : ℤ) (c : ℝ) :=
  {ω | ¬ ∃ k ∈ weightsAt (N ω) (marks (M ω)) 0 t x y, c ≤ (k:ℝ)}

end Chord

open Chord

/-- Physical speeds bounded by b strictly below α. The loss T^0.43
is little-o of every tolerance at least T^0.44. The cutoff may
depend on the input law, b, V and q, never on the two sites. -/
def VelocityRun.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ b V q : ℝ, 0 < b → b < (α:ℝ) → 1 < V →
        v 0 ≤ (((α:ℝ)-b)/2)*(V-1) → 8 ≤ q →
        ∀ᶠ T : ℝ in atTop, ∀ t : Time,
          T^((42:ℝ)/100) ≤ (t:ℝ) → (t:ℝ) ≤ T^((801:ℝ)/1000) →
          ∀ x y : ℤ, |(x:ℝ)-y| ≤ b*t →
            let F := missedLink N M t x y (bestValue v V t ((x:ℝ)-y) - T^((43:ℝ)/100))
            NullMeasurableSet F P ∧ P.real F ≤ T^(-10*q)

end TetrominoDeposition.Cell
