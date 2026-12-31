/-
Le Chen. A panel group fits beside a cut and gives a small box. Book, Chapter 16.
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

lemma length_sq (hr : PowerReady S M d D) (h : S.Physical v)
    (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) :
    (M^(d/6))^2 ≤ M/2 := by
  have hx := Real.one_le_rpow hr.base (power_xi h hd.1).1.le
  have hd' : d ≤ 1 := by linarith only [hd.2.trans_le (min_le_right _ _)]
  have hg := hr.geometry.trans (Real.rpow_le_self_of_one_le hr.base hd')
  linarith only [hg,mul_le_mul_of_nonneg_right hx (sq_nonneg (M^(d/6))),sq_nonneg (M^(d/6))]

lemma group_span (hr : PowerReady S M d D) (hs : 0 < s) :
    numPanels M d * panelLength M d s ≤ s*(M^(d/6))^2 := by
  have hq := zero_lt_two.trans_le hr.panels
  refine (mul_le_mul_of_nonneg_right hr.panel_count.2.2 (mul_pos hs hq).le).trans_eq ?_
  ring

lemma small_radius (hr : PowerReady S M d D) (h : S.Physical v) (hs : S.t₀ ≤ s) :
    6*radius S M d s ≤ M^d*S.W s := by
  have hs₀ := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have ht := (hr.panel_start h hs).1
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast hr.panel_count.1
  have hu := ht.trans (le_mul_of_one_le_left (hs₀.trans_le ht).le hm)
  have he := (div_le_iff₀' hs₀).mpr (hr.group_span hs₀)
  have hw := (power_width_linear h hs hu).trans
    (mul_le_mul_of_nonneg_right he (power_width_pos h hs₀).le)
  have hM := zero_lt_one.trans_le hr.base
  unfold radius
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr.geometry (power_width_pos h hs₀).le

lemma cover_radius (hr : PowerReady S M d D) (h : S.Physical v)
    (hd : 0 < d) (hs : S.t₀ ≤ s) :
    2*D*S.W (panelLength M d s) ≤ radius S M d s ∧
    M^(eta S d)*S.W (numPanels M d * panelLength M d s) ≤ radius S M d s := by
  have ht₀ := (zero_lt_one.trans_le (h.t₀_ge.trans hs)).trans_le (hr.panel_start h hs).1
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast hr.panel_count.1
  have hu := le_mul_of_one_le_left ht₀.le hm
  have hη : eta S d ≤ xi S d := (min_le_left _ _).trans (half_le_self (power_xi h hd).1.le)
  exact ⟨mul_le_mul hr.width (power_width_mono h ht₀ hu) (power_width_pos h ht₀).le
      (Real.rpow_nonneg (zero_le_one.trans hr.base) _),
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr.base hη)
      (power_width_pos h (ht₀.trans_le hu)).le⟩

end TetrominoDeposition.Shells.Diameter.PowerReady
