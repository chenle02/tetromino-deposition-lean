/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowTarget
public import TetrominoDeposition.Cell.LaterWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t a : Time} {x y z i : ℤ} {g : Mark}
  {u v δ : ℝ} {side : EndFixed} {m : ℕ}

/-- Start the long scoring block here. -/
def scoringStart (side : EndFixed) (s : Time) : Time :=
  match side with
  | .output => 0
  | .input => s

/-- Start the connection here. -/
def reserveStart (side : EndFixed) (t : Time) : Time :=
  match side with
  | .output => t
  | .input => 0

lemma connect_leg (h : 0 ≤ passage n b s t x y) (u : ℝ) :
    leg n b s t x y u (u * ((x : ℝ) - y)) :=
  ⟨0,by simpa only [WithBot.coe_zero] using h,by simp⟩

lemma join_connection (hn : good n) (hd : exactDepth n)
    (hp : 0 ≤ passage n b (reserveStart side t) (reserveStart side t+s)
      (side.start 0 z) (side.finish 0 z)) :
    (laterScores (scoringStart side s) (scores n b) z (initialWindow t) side u).1 +
      u * ((side.start 0 z : ℝ) - side.finish 0 z) ≤
        (scores n b 0 (initialWindow (t+s)) side u).1 := by
  have hl := connect_leg hp u
  cases side
  · simp only [reserveStart,scoringStart,EndFixed.start,EndFixed.finish,zero_add,later_zero] at *
    have e := winning_leg hn hd b (initialWindow t) z .output u
    have r := e.join hn (bot_le : (0 : Time) ≤ t) le_self_add hl
    exact r.to_output (v := initialWindow (t+s)) hn hd
  · simp only [reserveStart,scoringStart,EndFixed.start,EndFixed.finish,zero_add] at *
    have e := later_win hn hd b s t z .input u
    have r := hl.join hn (bot_le : (0 : Time) ≤ s) le_self_add e
    rw [add_comm t s,add_comm]
    exact r.to_input (v := initialWindow (s+t)) hn hd

end TetrominoDeposition.Cell
