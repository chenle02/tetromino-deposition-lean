/-
Le Chen. Pay for each displacement by one third of the diameter threshold. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {s T M α x e : ℝ}

lemma mesh_width (h : S.Physical v) (hs : S.t₀ ≤ s) (ht : s ≤ T)
    (hM : 1 ≤ M) (hα : M^α ≤ T/s) (hp : 3*S.R^2 ≤ M^(α*S.a*2-x-e)) :
    3 * (M^x*S.W s) ≤ M^(-e)*S.W T := by
  have hs₀ := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have hM₀ := zero_lt_one.trans_le hM
  have hR := zero_lt_one.trans_le h.R_ge
  have hB := h.pos s hs₀
  have hr := (div_le_div_iff₀ hR hB).mp (h.ratios s T hs ht).1
  have hb : (M^α)^S.a * S.B s ≤ S.B T*S.R :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Real.rpow_nonneg hM₀.le _) hα h.a_pos.le) hB.le).trans hr
  have hu : M^(α*S.a*2)*S.W s ≤ S.W T*S.R^2 := by
    rw [← Real.rpow_mul hM₀.le] at hb
    have hu' := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow,mul_pow,← Real.rpow_two (M^(α*S.a)),← Real.rpow_mul hM₀.le] at hu'
    exact hu'
  have hq : 3*S.R^2*M^x ≤ M^(-e)*M^(α*S.a*2) := by
    refine (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hM₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hM₀,← Real.rpow_add hM₀]
    congr 1
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hR 2)
  linarith only [mul_le_mul_of_nonneg_right hq (power_width_pos h hs₀).le,
    mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hM₀.le (-e))]

end TetrominoDeposition.Shells.Diameter
