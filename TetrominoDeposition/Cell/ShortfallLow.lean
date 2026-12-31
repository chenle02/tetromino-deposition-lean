/-
Le Chen. The low event is measurable and decreasing under insertion. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallWitness

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {n : Counts} {b : Bits} {t s u : Time} {x y q i c : ℤ}
  {k : ℕ} {e : Bool} {X : ClockField} {a : ℝ} {w : Set Time} {cs : List ℤ}

def low (t : Time) (a : ℝ) (I : ℤ → Prop) : Set ClockField :=
  {X | ∀ y, I y → ∀ k q, witness X k t y q → (q : ℝ) ≤ a}

lemma low_meas (t : Time) (a : ℝ) (I : ℤ → Prop) : MeasurableSet (low t a I) :=
  test_forall fun y => test_imp (MeasurableSet.const _) <| test_forall fun k =>
    test_forall fun q => test_imp (witness_meas k t y q) (MeasurableSet.const _)

lemma low_down {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : unitInterval)
    (Y : Ω → ClockField) (t : Time) (a : ℝ) (I : ℤ → Prop) :
    MonotoneByInsertion P α Y false (low t a I) := by
  intro p _
  exact Eventually.of_forall fun u => Eventually.of_forall fun ω => by
    simp only [Bool.false_eq_true,ite_false]
    exact fun h y hy k q hw => h y hy k q (witness_insert _ _ hw)

end Shortfall

end TetrominoDeposition.Cell
