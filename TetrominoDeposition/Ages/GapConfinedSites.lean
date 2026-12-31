/-
Le Chen. Spacing disjoint copies while keeping both ends in the enlarged box. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedRegion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Confined

variable {W : ℝ} {n : ℕ}

def center (W : ℝ) (i : Fin n) : ℤ := i.val * (⌈3*W⌉₊ : ℤ)

lemma center_gap (hW : 1 ≤ W) {i j : Fin n} (h : i < j) :
    (center W i : ℝ) + 2*W < center W j := by
  have hij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
  have hsep := mul_le_mul_of_nonneg_right hij (Nat.cast_nonneg (α:=ℝ) ⌈3*W⌉₊)
  unfold center
  push_cast
  linarith only [hsep,Nat.le_ceil (3*W),hW]

lemma center_bound (hW : 1 ≤ W) (i : Fin n) {x : ℤ} (hx : |(x:ℝ)| ≤ W) :
    |((x+center W i : ℤ):ℝ)| ≤ (5*(n:ℝ)+1)*W := by
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have hp : 0 < W := by linarith
  have hc : (⌈3*W⌉₊ : ℝ) ≤ 5*W := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 3*W by positivity),hW]
  have hd : (i.val:ℝ)*⌈3*W⌉₊ ≤ (n:ℝ)*(5*W) :=
    mul_le_mul hi hc (by positivity) (by positivity)
  unfold center
  push_cast
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show (0:ℝ) ≤ (i.val:ℝ)*⌈3*W⌉₊ by positivity)]
  linarith only [hx,hd]

lemma sites_disjoint (hW : 1 ≤ W) (a T : Time) (p : Tag) :
    Pairwise fun i j : Fin n => Disjoint (sites a T (center W i) W p)
      (sites a T (center W j) W p) := by
  intro i j hij
  unfold sites
  split_ifs with hi hj
  · have hi' := abs_le.mp hi
    have hj' := abs_le.mp hj
    push_cast at hi' hj'
    rcases lt_or_gt_of_ne hij with h | h
    · linarith only [hi'.2,hj'.1,center_gap hW h]
    · linarith only [hi'.1,hj'.2,center_gap hW h]
  all_goals simp

end Confined

end TetrominoDeposition.Ages.Diagram
