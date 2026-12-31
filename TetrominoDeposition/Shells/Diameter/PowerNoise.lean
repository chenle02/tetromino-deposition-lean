/-
Le Chen. Pay for the test fluctuations with the strict width exponent. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter.PowerReady

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {M d D s : ℝ}

lemma noise_scale (hr : PowerReady S M d D) (h : S.Physical v) :
    8*M^(3*cutExponent S d)*M^(xi S d)*(S.R^2*(numPanels M d:ℝ)^(2*S.b)) ≤
      numPanels M d := by
  have hM := zero_lt_one.trans_le hr.base
  have hb := h.a_pos.trans h.ab
  have hm := Real.rpow_le_rpow (Nat.cast_nonneg _) hr.panel_count.2.2
    (by positivity : 0 ≤ 2*S.b)
  have hp := mul_le_mul hr.noise hm (by positivity) (by positivity)
  have he : M^(cutExponent S d)*(M^(d/6))^(2*S.b)*M^(3*cutExponent S d)*M^(xi S d) =
      M^(d/6) := by
    rw [← Real.rpow_mul hM.le,← Real.rpow_add hM,← Real.rpow_add hM,← Real.rpow_add hM]
    congr 1
    linarith only [power_identity S d]
  have hu := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ M^(3*cutExponent S d)*M^(xi S d))
  linarith only [hu,he,hr.panel_count.2.1]

lemma noise_radius (hr : PowerReady S M d D) (h : S.Physical v) (hs : S.t₀ ≤ s) :
    8*M^(3*cutExponent S d)*radius S M d s ≤ numPanels M d*S.W (panelLength M d s) := by
  have hM := zero_lt_one.trans_le hr.base
  have ht := hs.trans (hr.panel_start h hs).1
  have ht₀ := zero_lt_one.trans_le (h.t₀_ge.trans ht)
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast hr.panel_count.1
  have hw := power_width_strict h ht hm
  unfold radius
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hr.noise_scale h) (power_width_pos h ht₀).le

end TetrominoDeposition.Shells.Diameter.PowerReady
