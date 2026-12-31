/-
Le Chen. At the old origin both colour counts start at zero. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.ForwardRegular

@[expose] public section
noncomputable section

open Function
open scoped NNReal

namespace TetrominoDeposition.Shells.AxisShift

open Cell (Axis ClockField AxisZ moveForward storeField fieldOf)
open Graphical (regular ring Counts Time)

lemma old_launch (x : Axis) (a u : Time) (i : ℤ) (e : Bool) :
    Launch (sealedPair x) ((a:ℝ)-u) (i,e) ↔
      (u ≤ a ∧ ring (channel x.1 e) i (a-u)) ∨
      (a < u ∧ ring (channel x.2 e) i (u-a)) := by
  rcases lt_trichotomy u a with h|h|h
  · have hp : 0 < (a:ℝ)-u := sub_pos.mpr h
    have he : ((a:ℝ)-u).toNNReal = a-u := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ hp.le,NNReal.coe_sub h.le]
    rw [first_launch x hp,he]
    simp only [h.le,h.not_gt,true_and,false_and,or_false]
  · subst u
    simp [no_zero,ring]
  · have hp : (a:ℝ)-u < 0 := sub_neg.mpr h
    have he : ((u:ℝ)-a).toNNReal = u-a := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (show (a:ℝ) ≤ u from h.le)),NNReal.coe_sub h.le]
    rw [second_launch x hp,neg_sub,he]
    simp only [h,h.not_ge,true_and,false_and,false_or]

lemma behind {x : Axis} (h : RegularAxis (sealedPair x)) (a : Time)
    {t : ℝ} (ht : t < 0) (i : ℤ) (e : Bool) :
    Launch (sealedPair (moveForward a x)) t (i,e) ↔ Launch (sealedPair x) (t+a) (i,e) := by
  rw [second_launch _ ht]
  have hh := channel_regular h e
  have hu : 0 < (-t).toNNReal := Real.toNNReal_pos.mpr (neg_pos.mpr ht)
  change ring (back a (channel x.1 e) (channel x.2 e)) i (-t).toNNReal ↔ _
  rw [back_ring hh.1 hh.2 hu,← old_launch, Real.coe_toNNReal _ (neg_pos.mpr ht).le,
    sub_neg_eq_add,add_comm]

end TetrominoDeposition.Shells.AxisShift
