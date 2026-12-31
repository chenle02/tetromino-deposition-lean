/-
Le Chen. The backward reader across the old origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ElapsedRings

@[expose] public section
noncomputable section

open Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.AxisShift

open Graphical

variable {n m : Counts} {a t : Time}

/-- At elapsed t ≤ a count the old first half on [a−t,a).
Beyond a continue on the old second half. -/
def back (a : Time) (n m : Counts) : Counts :=
  fun i t => (leftLim (n i) a - leftLim (n i) (a-t)) + m i (t-a)

lemma back_prefix (hm : regular m) (h : t ≤ a) (i : ℤ) :
    back a n m i t = leftLim (n i) a - leftLim (n i) (a-t) := by
  simp only [back,tsub_eq_zero_of_le h,(hm i).1,add_zero]

lemma back_beyond (hn : regular n) (h : a ≤ t) (i : ℤ) :
    back a n m i t = leftLim (n i) a + m i (t-a) := by
  rw [back,tsub_eq_zero_of_le h,
    leftLim_eq_of_isBot (show IsBot (0 : Time) from fun _ => bot_le),(hn i).1,Nat.sub_zero]

lemma back_mono (hn : regular n) (hm : regular m) (a : Time) (i : ℤ) :
    Monotone (back a n m i) := by
  intro s t h
  exact Nat.add_le_add
    (Nat.sub_le_sub_left ((hn i).2.1.leftLim (tsub_le_tsub_left h a)) _)
    ((hm i).2.1 (tsub_le_tsub_right h a))

lemma back_cadlag (hn : regular n) (hm : regular m) (a : Time) (i : ℤ) :
    IsCadlag (back a n m i) := by
  refine ⟨?_,fun t => ⟨_,(back_mono hn hm a i).tendsto_leftLim t⟩⟩
  intro t
  have h₁ : Continuous (fun s : Time => a-s) := by fun_prop
  have h₂ : Continuous (fun s : Time => s-a) := by fun_prop
  have hx : ContinuousWithinAt (fun s => leftLim (n i) (a-s)) (Ioi t) t :=
    (continuousWithinAt_leftLim_Iic ((hn i).2.1.tendsto_leftLim (a-t))).comp
      (f := fun s => a-s) h₁.continuousWithinAt (fun _ h => tsub_le_tsub_left (le_of_lt (show t < _ from h)) a)
  have hy : ContinuousWithinAt (fun s => m i (s-a)) (Ioi t) t :=
    (continuousWithinAt_Ioi_iff_Ici.mp ((hm i).2.2.1.isRightContinuous (t-a))).comp
      (f := fun s => s-a) h₂.continuousWithinAt (fun _ h => tsub_le_tsub_right (le_of_lt (show t < _ from h)) a)
  have hc : Continuous (fun k : ℕ => leftLim (n i) a - k) := continuous_of_discreteTopology
  exact (hc.continuousAt.comp_continuousWithinAt hx).add hy

end TetrominoDeposition.Shells.AxisShift
