/-
Le Chen. Reflect both halves for a negative change of origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Forward

@[expose] public section
noncomputable section

open Function
open scoped NNReal

namespace TetrominoDeposition.Shells.AxisShift

open Cell (Axis ClockField AxisZ moveForward storeField fieldOf)
open Graphical (regular ring Counts Time)

variable {x : Axis}

lemma swap_regular (h : RegularAxis (sealedPair x)) :
    RegularAxis (sealedPair x.swap) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := present h
  exact ⟨m,n,c,b,hm,hn,rfl⟩

lemma swap_launch (x : Axis) (t : ℝ) (i : ℤ) (e : Bool) :
    Launch (sealedPair x.swap) t (i,e) ↔ Launch (sealedPair x) (-t) (i,e) := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [second_launch _ ht,first_launch _ (neg_pos.mpr ht)]
    rfl
  · subst t
    simp [no_zero]
  · rw [first_launch _ ht,second_launch _ (neg_neg_of_pos ht),neg_neg]
    rfl

def temporal (a : ℝ) (x : Axis) : Axis :=
  if 0 ≤ a then moveForward a.toNNReal x else (moveForward (-a).toNNReal x.swap).swap

lemma signed (h : RegularAxis (sealedPair x)) (a : ℝ) :
    RegularAxis (sealedPair (temporal a x)) ∧ ∀ t i e,
      Launch (sealedPair (temporal a x)) t (i,e) ↔
        t ≠ 0 ∧ Launch (sealedPair x) (t+a) (i,e) := by
  unfold temporal
  split
  · next ha =>
    refine ⟨forward_regular _ h,fun t i e => ?_⟩
    rw [forward h,Real.coe_toNNReal _ ha]
  · next ha =>
    have hs := swap_regular h
    refine ⟨swap_regular (forward_regular _ hs),fun t i e => ?_⟩
    rw [swap_launch,forward hs,swap_launch,Real.coe_toNNReal _ (neg_nonneg.mpr (le_of_not_ge ha)),
      neg_ne_zero,← neg_add,neg_neg]

end TetrominoDeposition.Shells.AxisShift
