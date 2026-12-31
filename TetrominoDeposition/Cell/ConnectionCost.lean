/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ConnectLeg

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t a : Time} {x y z i : ℤ} {g : Mark}
  {u v δ : ℝ} {side : EndFixed} {m : ℕ}

lemma displacement (side : EndFixed) (j : ℕ) :
    |((side.start 0 j - side.finish 0 j : ℤ) : ℝ)| = j := by
  cases side <;> simp [EndFixed.start,EndFixed.finish]

lemma origin_comparison (hn : good n) (hd : exactDepth n) (j : ℕ)
    (hp : 0 ≤ passage n b (reserveStart side t) (reserveStart side t+s)
      (side.start 0 j) (side.finish 0 j)) (u : ℝ) :
    (laterScores (scoringStart side s) (scores n b) j (initialWindow t) side u).1 - |u| * j ≤
        lineScore n b 0 (initialWindow (t+s)) side u := by
  refine le_trans ?_ (join_connection (u := u) hn hd hp)
  rw [sub_eq_add_neg]
  apply add_le_add_right
  have e := neg_abs_le (u * ((side.start 0 j : ℝ) - side.finish 0 j))
  have d := displacement side j
  rw [Int.cast_sub] at d
  rw [abs_mul,d] at e
  exact e

def badMove {Ω : Type*} (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (t : Time) (m j : ℕ) : Set Ω :=
  {ω | passage (N ω) (B ω) (reserveStart side t) (reserveStart side t+m)
    (side.start 0 j) (side.finish 0 j) < 0}

end TetrominoDeposition.Cell
