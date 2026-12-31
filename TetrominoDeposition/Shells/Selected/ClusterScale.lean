/-
Le Chen. A short panel has enough width, and together they cover the piece cost. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterScheme
public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster.Scheme

variable {S : Scales} {v : ℝ → ℝ} {T θ κ δ c d r : ℝ} {N n : ℕ}
  (h : Scheme T θ κ δ c d N n r)

include h

lemma panel_piece : r ≤ n*r := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.panels
  exact le_mul_of_one_le_left h.pos.le hn

lemma wide (hp : S.Physical v) (hT : 1 ≤ T) (hθ : 0 < θ) (ht : S.t₀ ≤ r) :
    T^(-δ)*S.W T ≤ d*S.W r := by
  have h₁ := Real.rpow_le_self_of_one_le hT (by linarith : 1-θ ≤ 1)
  have he : r ≤ T := by linarith only [h.pos,h.panel_piece,h.fit,h₁]
  have hu := power_width_linear hp ht he
  refine (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (zero_le_one.trans hT) _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.width (power_width_pos hp h.pos).le

lemma cost_factor (hT : 0 < T) (hc : 0 < c) :
    T^(θ/4)*Real.sqrt n ≤ c*n := by
  apply le_of_sq_le_sq _ (mul_nonneg hc.le (Nat.cast_nonneg _))
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    ← Real.rpow_two (T^(θ/4)),← Real.rpow_mul hT.le,show θ/4*2 = θ/2 by ring]
  linarith only [mul_le_mul_of_nonneg_right h.budget (Nat.cast_nonneg (α := ℝ) n)]

lemma pay (hp : S.Physical v) (hT : 0 < T) (hc : 0 < c) (ht : S.t₀ ≤ r) :
    T^(θ/4)*S.B (n*r) ≤ c*n*S.B r := by
  have hu := (hp.ratios _ _ ht h.panel_piece).2.2
  rw [mul_div_cancel_right₀ _ h.pos.ne'] at hu
  have hb := hp.pos r h.pos
  have hd := (div_le_iff₀ hb).mp hu
  refine (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hT.le _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.cost_factor hT hc) hb.le

end Cluster.Scheme

end TetrominoDeposition.Shells.Selected
