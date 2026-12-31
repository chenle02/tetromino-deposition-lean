/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.DepthTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

/-- Keep the full grid size M fixed. When m bins remain, choosing
bin M-(i+1) leaves exactly the last i bins for the continuation. -/
def forwardGrid (N : Ω → Counts) (s r : Time) (J C : Finset ℤ) (M : ℕ) :
    ℕ → ℤ → ℕ → Set Ω
  | 0, _, _ => univ
  | k+1, x, m =>
    ⋃ i ∈ Finset.range m, ⋃ c ∈ C, ⋃ j ∈ J,
      occupied N s r (x-c,M-(i+1)) ∩ forwardGrid N s r J C M k (x-c+j) i

lemma forwardGrid_meas (h : Clocks P N) (s r : Time) (J C : Finset ℤ)
    (M k : ℕ) (x : ℤ) (m : ℕ) : MeasurableSet (forwardGrid N s r J C M k x m) := by
  induction k generalizing x m with
  | zero => simp [forwardGrid]
  | succ k ih =>
    rw [forwardGrid]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
          (measurable_occupied h _ _ _).inter (ih _ _)

end TetrominoDeposition.Cell
