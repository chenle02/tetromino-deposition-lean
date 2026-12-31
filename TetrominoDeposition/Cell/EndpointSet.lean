/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.RouteSize
public import TetrominoDeposition.Cell.Extent
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {x y z q : ℤ} {J C : Finset ℤ} {s t u r : Time} {m k : ℕ}
variable {b : Marks}

theorem ends_finite (hn : good n) (hex : exactDepth n) (hst : s ≤ t) :
    {y | passage n b s t x y ≠ ⊥}.Finite := by
  let k := extent (seek .input n outputs inputs s t x)
  apply (finite_Icc (x - 4*(k : ℤ)) (x + 4*(k : ℤ))).subset
  intro y hy
  obtain ⟨q,_,cs,h⟩ := optimal_weight hn hst hy
  have hbound : cs.length ≤ k :=
    (hex .input outputs inputs s t hst x _).mp (route_search (all_fit b) h .input)
  have hd := abs_le.mp (route_size h).1
  exact mem_Icc.mpr (by omega)

lemma both_endpoints (hn : good n) (hex : exactDepth n) (hst : s ≤ t) :
    let I := {x | passage n b s t x z ≠ ⊥}
    let O := {y | passage n b s t z y ≠ ⊥}
    I.Finite ∧ I.Nonempty ∧ O.Finite ∧ O.Nonempty := by
  have he : passage n b s t z z ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le (by exact WithBot.bot_lt_coe (0 : ℤ)) (passage_stay hn hst))
  exact ⟨starts_finite hn hst,⟨z,he⟩,ends_finite hn hex hst,⟨z,he⟩⟩

end TetrominoDeposition.Cell
