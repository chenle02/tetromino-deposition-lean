/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.FreshTrackingTarget
public import TetrominoDeposition.Cell.PieceTolerance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

def remainingPart (l : Time) := (1-share).toNNReal*l
def takenPart (l : Time) := share.toNNReal*l

lemma remaining_real (l : Time) :
    (remainingPart l : ℝ) = (1-share)*(l:ℝ) := by
  simp [remainingPart,Real.coe_toNNReal _ rest_pos.le]

lemma taken_real (l : Time) : (takenPart l : ℝ) = share*(l:ℝ) := by
  simp [takenPart,Real.coe_toNNReal _ share_pos.le]

lemma split_piece (l : Time) : remainingPart l + takenPart l = l := by
  apply NNReal.eq
  rw [NNReal.coe_add,remaining_real,taken_real]
  ring

lemma track_succ (s : Time) (i : ℕ) :
    trackTime s (i+1) = remainingPart (trackTime s i) := by
  rw [trackTime,pow_succ',mul_assoc]
  rfl

lemma track_real (s : Time) (i : ℕ) :
    (trackTime s i : ℝ) = (1-share)^i*(s:ℝ) := by
  simp [trackTime,Real.coe_toNNReal _ rest_pos.le]

lemma track_order (s : Time) : Antitone (trackTime s) := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [track_succ]
  exact le_trans le_self_add (split_piece _).le

lemma track_initial (s : Time) : trackTime s 0 = s := by simp [trackTime]

lemma track_le (s : Time) (i : ℕ) : trackTime s i ≤ s :=
  ((track_order s) (Nat.zero_le i)).trans_eq (track_initial _)

lemma taken_long (hu : 1000 ≤ (l:ℝ)) : 1 ≤ (takenPart l : ℝ) := by
  rw [taken_real,share]
  linarith

end Chord

end TetrominoDeposition.Cell
