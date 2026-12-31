/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.FollowOrder
public import TetrominoDeposition.Cell.ParentPieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

lemma compare_parents (hn : good n) (hc : Legal b C) (hd : Legal b D)
    (hle : C ≤ D) (hw : BddAbove w) (hxy : x ≤ y) :
    (selected n C w x).2.1 ≤ (selected n D w y).2.1 :=
  follows_order_bounded hn.1 hc hd hle _ (Nat.lt_succ_self _)
    hxy (selected_spec hn hc hw x) (selected_spec hn hd hw y)

theorem parentPaths : ParentPaths := by
  intro n hn b C hc P w hw
  refine ⟨fun _ _ => follows_iff hn hc hw,fun _ he => selected_route hn hc hw he,
    fun _ _ hxy => compare_parents hn hc hc le_rfl hw hxy,
    fun _ hd hl _ _ hxy => compare_parents hn hc hd hl hw hxy,?_⟩
  rintro a d rfl sep y
  exact selected_pieces hn hc hw sep y

end TetrominoDeposition.Cell
