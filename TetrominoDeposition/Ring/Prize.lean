/-
Le Chen. Prizes and translation by half a circumference. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplittingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M L : ℕ}

def prize (v : Option Visit) (f g : Surface M) (s : ℝ) (w : List (Letter M)) : ℝ := by
  classical
  exact if wins v f g s w then 1 else 0

lemma prize_bounds (v : Option Visit) (f g : Surface M) (s : ℝ) (w : List (Letter M)) :
    0 ≤ prize v f g s w ∧ prize v f g s w ≤ 1 := by
  unfold prize
  split <;> norm_num

lemma twin_add (i : ZMod (2*L)) : twin i = i + (L : ZMod (2*L)) := by
  simp [twin]

lemma twin_twin (i : ZMod (2*L)) : twin (twin i) = i := by
  have h : (L : ZMod (2*L)) + L = 0 := by
    rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]
  rw [twin_add,twin_add,add_assoc,h,add_zero]

lemma twin_ne [NeZero L] (i : ZMod (2*L)) : twin i ≠ i := by
  rw [twin_add]
  intro h
  have e : (L : ZMod (2*L)) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have hl := NeZero.pos L
  have hlt : L < 2*L := by omega
  have hh := ZMod.val_natCast_of_lt hlt
  rw [e,ZMod.val_zero] at hh
  omega

end TetrominoDeposition.Ring
