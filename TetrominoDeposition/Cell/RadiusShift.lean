/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.InputRadius

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {s t : Time} {x y a b : ℤ}
  {f g h : Profile ℝ} {w : Window} {k l : ℕ} {u v : ℝ}

lemma radius_move (hn : good n) (m : Marks) (a : Time) (w : Window) (y : ℤ) :
    inputRadius w y (resumeAt a (n,m)) = inputRadius (moveWindow a w) y (n,m) := by
  have he (x q : ℤ) : probe w x y q (resumeAt a (n,m)) ↔
      probe (moveWindow a w) x y q (n,m) := by
    let r := resumeAt a (n,m)
    change probe w x y q (r.1,r.2) ↔ _
    rw [probe_iff (show good r.1 from elapsed_good hn a),probe_iff hn]
    have eq : weightsAt r.1 r.2 w.val.1 w.val.2 x y =
        weightsAt n m (a+w.val.1) (a+w.val.2) x y := by
      ext i
      exact exists_congr fun cs => (resume_routes hn a m).2 w y cs x i
    rw [eq]
    rfl
  apply congrArg extent
  funext j
  simp only [reachesOut,he]

/-- Both ends use the same later clocks. -/
def padding (k : ℕ) (w : Window) (r : Catalogue) :=
  inputRadius w (-(k:ℤ)) r + inputRadius w k r

lemma padding_meas (k : ℕ) (w : Window) : Measurable (padding k w) :=
  (inputRadius_meas _ _).add (inputRadius_meas _ _)

lemma padding_spec (hn : good n) (hd : exactDepth n) (m : Marks) (w : Window) (k : ℕ) :
    let l := padding k w (n,m)
    startsNear n m w (-(k:ℤ)) l ∧ startsNear n m w k l := by
  exact ⟨fun cs x q h => ((radius_spec hn hd w _ m).1 cs x q h).trans
    (Int.ofNat_le.mpr (Nat.le_add_right _ _)),
    fun cs x q h => ((radius_spec hn hd w _ m).1 cs x q h).trans
    (Int.ofNat_le.mpr (Nat.le_add_left _ _))⟩

end TetrominoDeposition.Cell
