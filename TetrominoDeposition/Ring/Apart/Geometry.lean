/-
Le Chen. The two windows of lifts project to disjoint sets of sites. Book L:rc-apart, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Geometry
import Mathlib.Tactic.Lift

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Separation

open Lift

private lemma val_le_lift (L : ℕ) {d : ℤ} (hd : 0 ≤ d) :
    ((d : ZMod L).val : ℝ) ≤ (d:ℝ) := by
  lift d to ℕ using hd
  simp only [Int.cast_natCast,ZMod.val_natCast]
  exact_mod_cast Nat.mod_le d L

/-- Either sign of a lift gives an upper bound on the shorter arc. -/
private lemma far_lift {L : ℕ} {x y : ZMod L}
    (far : L ≤ 3 * min (y-x).val (x-y).val) {d : ℤ} (hd : (d : ZMod L) = y-x) :
    (L:ℝ) ≤ 3 * |(d:ℝ)| := by
  rcases le_total 0 d with h | h
  · have h₁ : (L:ℝ) ≤ 3 * ((y-x).val:ℝ) := by
      exact_mod_cast far.trans (Nat.mul_le_mul_left 3 (min_le_left _ _))
    rw [← hd] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      ((val_le_lift L h).trans (le_abs_self _)) (by norm_num))
  · have h₂ : (L:ℝ) ≤ 3 * ((x-y).val:ℝ) := by
      exact_mod_cast far.trans (Nat.mul_le_mul_left 3 (min_le_right _ _))
    have hn : ((-d : ℤ) : ZMod L) = x-y := by rw [Int.cast_neg,hd,neg_sub]
    rw [← hn,Int.cast_neg] at h₂
    have hl := val_le_lift L (neg_nonneg.mpr h)
    simp only [Int.cast_neg] at hl
    exact h₂.trans (mul_le_mul_of_nonneg_left (hl.trans (neg_le_abs _)) (by norm_num))

lemma far_disjoint {L : ℕ} [NeZero L] {x y : ZMod L} {b : ℝ}
    (hb : b^2 ≤ (L:ℝ)) (far : L ≤ 3 * min (y-x).val (x-y).val) :
    Disjoint (rep L '' {i : ℤ | |(i:ℝ) - (x.val:ℤ)| ≤ (L:ℝ)/8})
      (rep L '' {j : ℤ | |(j:ℝ) - (y.val:ℤ)| ≤ b^2/16}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,he⟩
  have hij : (j : ZMod L) = (i : ZMod L) := ZMod.val_injective L (Int.ofNat_inj.mp he)
  let d := (i - (x.val:ℤ)) - (j - (y.val:ℤ))
  have hd : (d : ZMod L) = y-x := by
    simp only [d,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,hij,
      sub_sub_sub_cancel_left]
  have hf := far_lift far hd
  have hu : |(d:ℝ)| ≤ (L:ℝ)/8 + b^2/16 := by
    simp only [d,Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add hi hj)
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  linarith

end TetrominoDeposition.Ring.Separation
