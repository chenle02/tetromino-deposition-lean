/-
Le Chen. The two representatives above a site of the smaller ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Prize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {L : ℕ} [NeZero L]

def lower (i : ZMod L) : ZMod (2*L) := i.val

lemma lower_val (i : ZMod L) : (lower i).val = i.val :=
  ZMod.val_natCast_of_lt (by have := i.val_lt; omega)

lemma upper_val (i : ZMod L) : (twin (lower i)).val = i.val + L := by
  rw [twin_add,lower,← Nat.cast_add]
  exact ZMod.val_natCast_of_lt (by have := i.val_lt; omega)

lemma lower_first (i : ZMod L) : (lower i).val < (twin (lower i)).val := by
  rw [lower_val,upper_val]
  exact Nat.lt_add_of_pos_right (NeZero.pos L)

lemma two_reps (j : ZMod (2*L)) :
    lower (j.val : ZMod L) = j ∨ twin (lower (j.val : ZMod L)) = j := by
  by_cases h : j.val < L
  · left
    apply ZMod.val_injective
    rw [lower_val, ZMod.val_natCast_of_lt h]
  · right
    have hj := j.val_lt
    have eq : (j.val : ZMod L) = ((j.val-L : ℕ) : ZMod L) := by
      calc
        _ = (((j.val-L) + L : ℕ) : ZMod L) := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by rw [Nat.cast_add,ZMod.natCast_self,add_zero]
    apply ZMod.val_injective
    rw [upper_val,eq,ZMod.val_natCast_of_lt (show j.val-L < L by omega)]
    omega

lemma first_iff (j : ZMod (2*L)) : j.val < (twin j).val ↔ j.val < L := by
  generalize h : (j.val : ZMod L) = i
  have h' := two_reps j
  rw [h] at h'
  rcases h' with rfl|rfl
  · rw [lower_val,upper_val]
    have := i.val_lt
    omega
  · rw [twin_twin,lower_val,upper_val]
    omega

lemma lower_of_hit {i : ZMod L} {x : ℤ} (h : i = (x : ZMod L)) :
    lower i = (x : ZMod (2*L)) ∨ twin (lower i) = (x : ZMod (2*L)) := by
  have hh := two_reps (x : ZMod (2*L))
  rwa [ZMod.natCast_val,ZMod.cast_intCast (dvd_mul_left L 2),← h] at hh

lemma hit_of_lower {i : ZMod L} {x : ℤ}
    (h : lower i = (x : ZMod (2*L)) ∨ twin (lower i) = (x : ZMod (2*L))) :
    i = (x : ZMod L) := by
  have hh : (((x : ZMod (2*L)).val : ℕ) : ZMod L) = (x : ZMod L) := by
    rw [ZMod.natCast_val,ZMod.cast_intCast (dvd_mul_left L 2)]
  rw [← hh]
  rcases h with h|h
  · rw [← h,lower_val,ZMod.natCast_zmod_val]
  · rw [← h,upper_val,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]

end TetrominoDeposition.Ring.Lift
