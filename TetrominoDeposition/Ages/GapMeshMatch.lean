/-
Le Chen. Restore the slope normalization and the displacement of the rounded site. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapJensenDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

open Graphical

lemma mesh_match {P : Profile ℝ} {n : ℕ} {b h W ε L : ℝ} {i j : ℤ}
    (hb : 0 < b) (hh : b ≤ h) (hW : 0 < W) (he : 0 < ε) (hj : |(i:ℝ)-j| ≤ L)
    (hg : |P j - gapSlope b n P * (j:ℝ) * b| ≤ ε/2*(W*b))
    (hr : |P i-P j| + |gapSlope b n P| * (L*b) ≤ ε/2*(W*b)) :
    |P i - gapSlope h n P * (i:ℝ) * h| ≤ ε*(W*h) := by
  have hh' : 0 < h := hb.trans_le hh
  have hs : gapSlope h n P * (i:ℝ) * h = gapSlope b n P * (i:ℝ) * b := by
    unfold gapSlope
    field_simp
  let S := gapSlope b n P
  have hd : P i-S*(i:ℝ)*b =
      (P j-S*(j:ℝ)*b) + (P i-P j - S*(((i:ℝ)-j)*b)) := by ring
  have ha : |P i-P j - S*(((i:ℝ)-j)*b)| ≤ ε/2*(W*b) := by
    refine (abs_sub _ _).trans (le_trans ?_ hr)
    rw [abs_mul,abs_mul _ b,abs_of_pos hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hj hb.le) (abs_nonneg _))
  rw [hs,hd]
  refine (abs_add_le _ _).trans ((add_le_add hg ha).trans ?_)
  rw [← add_mul,add_halves]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hW.le) he.le

end TetrominoDeposition.Ages.Diagram
