/-
Le Chen. Bound the sum of missed-window probabilities by a negative power. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterScheme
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

namespace Cluster

variable {T θ κ δ c d r C : ℝ} {N n : ℕ}

lemma exp_sq {x : ℝ} (hx : 0 < x) : x^2 ≤ 4*Real.exp x := by
  have h : x/2 ≤ Real.exp (x/2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hh := pow_le_pow_left₀ (half_pos hx).le h 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at hh
  linarith

lemma Scheme.decay (h : Scheme T θ κ δ c d N n r) (hT : 0 < T) (hc : 0 < c) :
    2*N*Real.exp (-c*n) ≤ 80*T^(-(θ/2)) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.panels
  have he := exp_sq (mul_pos hc hn)
  have hw := mul_le_mul_of_nonneg_right h.count (Real.rpow_nonneg hT.le (θ/2))
  have hu := mul_le_mul_of_nonneg_right h.budget hn.le
  rw [neg_mul,Real.exp_neg,Real.rpow_neg hT.le,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hT _)]
  linarith only [he,hw,hu]

lemma Scheme.total (h : Scheme T θ κ δ c d N n r) (hT : 1 ≤ T)
    (hθ : 0 < θ) (hk : 2*θ < κ) (he : 2*θ < δ) (hc : 0 < c) (hC : 0 < C) :
    T^(-κ) + C*T^(-δ) + 2*N*Real.exp (-c*n) ≤ (81+C)*T^(-(θ/2)) := by
  have h₁ := Real.rpow_le_rpow_of_exponent_le hT (by linarith : -κ ≤ -(θ/2))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hT (by linarith : -δ ≤ -(θ/2))
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hC.le,h.decay (zero_lt_one.trans_le hT) hc]

end Cluster

end TetrominoDeposition.Shells.Selected
