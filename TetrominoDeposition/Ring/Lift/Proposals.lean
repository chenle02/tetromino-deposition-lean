/-
Le Chen. The endpoint parameters in the splitting program with no fixed background. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Last
public import TetrominoDeposition.Ring.Lift.Channels
public import TetrominoDeposition.Ring.SplittingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {M : ℕ} [NeZero M] {n : Counts} {T u s : Time}

/-- Chronological output of the first k proposals. The empty program
and the empty physical time interval are both allowed. -/
def batch (M : ℕ) [NeZero M] (e : Bool) (n : Counts) (b : Cell.Bits) (k : ℕ) :=
  fill univ (List.replicate k none) (choices n (fun _ => e) (rowsFor M e b))

lemma batch_eq (M : ℕ) [NeZero M] (e : Bool) (n : Counts) (b : Cell.Bits) (T : Time) :
    pairedWord univ T [] n (fun _ => e) (rowsFor M e b) =
      batch M e n b (total (sites M n) T) := by
  simp only [pairedWord,program,Nat.sub_zero,batch]

omit [NeZero M] in
lemma fill_last (k : ℕ) (z : ℕ → Slot M) :
    fill univ (List.replicate (k+1) none) z =
      fill univ (List.replicate k none) z ++ emit univ (z k) := by
  induction k generalizing z with
  | zero => simp [fill]
  | succ k ih =>
    rw [List.replicate_succ,fill,ih]
    rw [List.replicate_succ (n:=k),fill,List.append_assoc]

lemma batch_last (e : Bool) (b : Cell.Bits) (k : ℕ) :
    batch M e n b (k+1) =
      batch M e n b k ++ emit univ (((letter M n b k).1,e),(letter M n b k).2) := by
  unfold batch
  rw [fill_last, fixed_choices]

lemma private_batch (M : ℕ) [NeZero M] (n : Counts) (b : Cell.Bits) (k : ℕ) :
    batch M true n b k = (List.range k).map (letter M n b) := by
  induction k with
  | zero => simp [batch,fill]
  | succ k ih =>
    rw [batch_last,ih,List.range_succ]
    simp [emit]

lemma Cut.batch_eq (h : Cut M n T u s) (hn : regular n) {i : ZMod M} (hi : ring n i.val u)
    (b : Cell.Bits) :
    batch M false n b (total (sites M n) T) =
      batch M false n b (total (sites M n) s) ++
        emit univ ((i,false), Cell.cell (b (i.val,leftLim (n i.val) u))) := by
  rw [h.total_eq hn hi,batch_last,h.letter_eq hn hi]

end TetrominoDeposition.Ring.Lift
