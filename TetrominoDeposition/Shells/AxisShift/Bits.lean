/-
Le Chen. Recenter the two streams from their unmarked counts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Reversed
public import TetrominoDeposition.Shells.AxisShift.Tally
public import TetrominoDeposition.Cell.Elapsed

@[expose] public section
noncomputable section

open Function

namespace TetrominoDeposition.Shells.AxisShift

open Graphical (Counts Time regular)
open Cell (tally)

def frontBits (a : Time) (n : Counts) (b : Cell.Bits) : Cell.Bits :=
  fun p => b (p.1,n p.1 a + p.2)

def backBits (a : Time) (n : Counts) (b c : Cell.Bits) : Cell.Bits :=
  fun p => turned (leftLim (n p.1) a) (fun k => b (p.1,k)) (fun k => c (p.1,k)) p.2

lemma stream_front {n : Counts} (hn : regular n) (a : Time) (b : Cell.Bits) (e : Bool) :
    Cell.stream e (Cell.elapsed a n) (frontBits a n b) = Cell.elapsed a (Cell.stream e n b) := by
  funext i t
  change tally e (fun k => b (i,n i a+k)) (n i (a+t) - n i a) =
    tally e (fun k => b (i,k)) (n i (a+t)) - tally e (fun k => b (i,k)) (n i a)
  have h := tally_window e (fun k => b (i,k)) (n i a) (n i (a+t) - n i a)
  rw [Nat.add_sub_of_le ((hn i).2.1 le_self_add)] at h
  rw [h,Nat.add_sub_cancel_left]

lemma tally_left {n : Counts} (hn : regular n) (b : Cell.Bits) (e : Bool) (i : ℤ) (t : Time) :
    leftLim (Cell.stream e n b i) t = tally e (fun k => b (i,k)) (leftLim (n i) t) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h|h
  · subst t
    simp only [leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => bot_le)]
    rfl
  exact Cell.stream_left hn b e h

lemma stream_back {n m : Counts} (hn : regular n) (hm : regular m)
    (a : Time) (b c : Cell.Bits) (e : Bool) :
    Cell.stream e (back a n m) (backBits a n b c) =
      back a (Cell.stream e n b) (Cell.stream e m c) := by
  funext i t
  let K := leftLim (n i) a
  let L := leftLim (n i) (a-t)
  have hl : L ≤ K := (hn i).2.1.leftLim tsub_le_self
  have hz : L = 0 ∨ m i (t-a) = 0 := by
    rcases le_total a t with h|h
    · left
      unfold L
      rw [tsub_eq_zero_of_le h,leftLim_eq_of_isBot
        (show IsBot (0 : Time) from fun _ => bot_le),(hn i).1]
    · right
      rw [tsub_eq_zero_of_le h,(hm i).1]
  change tally e (turned K (fun k => b (i,k)) (fun k => c (i,k))) (K-L+m i (t-a)) =
    leftLim (Cell.stream e n b i) a - leftLim (Cell.stream e n b i) (a-t) +
      tally e (fun k => c (i,k)) (m i (t-a))
  rw [tally_left hn b e i a,tally_left hn b e i (a-t)]
  exact tally_back e _ _ K L _ hl hz

end TetrominoDeposition.Shells.AxisShift
