/-
Le Chen. A whole partition piece strictly inside each long interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Miss
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster

variable {T L h x y a r : ℝ} {N n : ℕ}

lemma piece (hL : 0 < L) (hN : N*L = T) (hh : 4*L ≤ h)
    (hx : 0 ≤ x) (hy : y ≤ T) (hxy : h ≤ y-x) :
    ∃ j < N, x < j*L ∧ j*L+L < y := by
  let j := ⌊x/L⌋₊+1
  have hj : x < j*L := by
    unfold j
    rw [Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
  have hj' : (j:ℝ)*L+L < y := by
    have hu := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hx hL.le))
    unfold j
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have he : (j:ℝ)*L < N*L := by linarith
  exact ⟨j,Nat.cast_lt.mp (lt_of_mul_lt_mul_right he hL.le),hj,hj'⟩

lemma piece_end (hL : 0 < L) (hN : N*L = T) {j : ℕ} (hj : j < N) :
    j*L+L ≤ T := by
  have he : (j:ℝ)+1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hj)
  linarith only [mul_le_mul_of_nonneg_right he hL.le,hN]

lemma front_inside (hr : 0 < r) (a : ℝ) (i : Fin n) :
    front a r i ∈ Icc (before a) (after (a+n*r)) := by
  have h₁ := le_add_of_nonneg_right (a := a) (mul_nonneg (Nat.cast_nonneg i.val) hr.le)
  have h₂ := add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr i.isLt) hr) a
  refine ⟨?_,Prod.Lex.le_iff.mpr (.inl h₂)⟩
  rcases h₁.eq_or_lt with he|he
  · exact (congrArg before he).le
  · exact Prod.Lex.le_iff.mpr (.inl he)

lemma piece_time {c : Layer} (hl : x < a) (hu : a+L < y)
    (hc : c ∈ Icc (before a) (after (a+L))) : time c ∈ Ioo x y :=
  ⟨hl.trans_le (Prod.Lex.monotone_fst _ _ hc.1),
    lt_of_le_of_lt (Prod.Lex.monotone_fst _ _ hc.2) hu⟩

end Cluster

end TetrominoDeposition.Shells.Selected
