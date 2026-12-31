/-
Le Chen. Launch correspondence for an origin on the first half. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Crossing

@[expose] public section
noncomputable section

open Function
open scoped NNReal

namespace TetrominoDeposition.Shells.AxisShift

open Cell (Axis ClockField AxisZ moveForward storeField fieldOf)
open Graphical (regular ring Counts Time)

variable {x : Axis}

lemma ahead (h : RegularAxis (sealedPair x)) (a : Time)
    {t : ℝ} (ht : 0 < t) (i : ℤ) (e : Bool) :
    Launch (sealedPair (moveForward a x)) t (i,e) ↔ Launch (sealedPair x) (t+a) (i,e) := by
  rw [first_launch _ ht,first_launch _ (add_pos_of_pos_of_nonneg ht a.coe_nonneg)]
  change ring (Cell.elapsed a (channel x.1 e)) i t.toNNReal ↔ _
  have he : a + t.toNNReal = (t + (a:ℝ)).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ ht.le,
      Real.coe_toNNReal _ (add_nonneg ht.le a.coe_nonneg),add_comm]
  rw [Cell.elapsed_ring (channel_regular h e).1 (Real.toNNReal_pos.mpr ht),he]

lemma forward (h : RegularAxis (sealedPair x)) (a : Time) (t : ℝ) (i : ℤ) (e : Bool) :
    Launch (sealedPair (moveForward a x)) t (i,e) ↔
      t ≠ 0 ∧ Launch (sealedPair x) (t+a) (i,e) := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [and_iff_right ht.ne]
    exact behind h a ht i e
  · subst t
    simp [no_zero]
  · rw [and_iff_right ht.ne']
    exact ahead h a ht i e

end TetrominoDeposition.Shells.AxisShift
