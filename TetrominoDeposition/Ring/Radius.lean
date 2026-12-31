/-
Le Chen. An integer search threshold and a bound on the number of near columns. Book, Chapter
6.
-/
module

public import TetrominoDeposition.Ring.LowerLog
public import TetrominoDeposition.Ring.FarSite
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

def threshold (L i : ℕ) := ⌈Real.log (16*(L:ℝ)^2) + 72*i/(L:ℝ)⌉₊

def neighborhood (L i : ℕ) := nearSites L (4 * threshold L i + 3)

lemma threshold_nonneg (L i : ℕ) [NeZero L] :
    0 ≤ Real.log (16*(L:ℝ)^2) + 72*i/(L:ℝ) := by
  have hL : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hp := pow_le_pow_left₀ zero_le_one hL 2
  exact add_nonneg (Real.log_nonneg (by linarith)) (by positivity)

lemma radius_card (L i : ℕ) [NeZero L] :
    ((neighborhood L i).card : ℝ) ≤ radiusBound L i := by
  have hn : (threshold L i : ℝ) < Real.log (16*(L:ℝ)^2) + 72*i/(L:ℝ) + 1 :=
    Nat.ceil_lt_add_one (threshold_nonneg L i)
  have hc : ((neighborhood L i).card : ℝ) ≤ 2*(4*(threshold L i:ℝ)+3)+1 := by
    exact_mod_cast card_nearSites L (4 * threshold L i + 3)
  unfold radiusBound radiusBase
  rw [mul_div_assoc] at hn
  rw [show 576 * (i:ℝ) / L = 576 * ((i:ℝ)/L) by ring]
  linarith only [hn,hc]

lemma radius_positive (L i : ℕ) [NeZero L] : 0 < radiusBound L i :=
  add_pos_of_pos_of_nonneg (radiusBase_pos L) (by positivity)

lemma threshold_exp (L i : ℕ) [NeZero L] :
    Real.exp (24 * Real.exp 1 * i / L) / Real.exp (threshold L i) ≤
      1 / (16*(L:ℝ)^2) := by
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [← Real.exp_sub, one_div,← Real.exp_log (by positivity : (0:ℝ) < 16*(L:ℝ)^2),← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have hm : Real.log (16*(L:ℝ)^2) + 72*i/(L:ℝ) ≤ (threshold L i : ℝ) :=
    Nat.le_ceil _
  have he : 24 * Real.exp 1 * i / L ≤ 72 * (i:ℝ) / L :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [Real.exp_one_lt_three]) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  linarith only [he,hm]

end TetrominoDeposition.Ring
