/-
Le Chen. Uniform scale estimates for the panels adjacent to a cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {d : ℝ}

/-- The constants do not depend on the small duration s. -/
lemma power_bounds (h : S.Physical v) (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4)))
    {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, S.t₀ ≤ s → PowerBounds S M d s D := by
  filter_upwards [power_ready h hd D] with M hr
  intro s hs
  have hs₀ := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  obtain ⟨ho,hl,hu⟩ := hr.panel_count
  obtain ⟨ht,hgain⟩ := hr.panel_start h hs
  obtain ⟨hw,hR⟩ := hr.cover_radius h hd.1 hs
  have ht₀ := hs₀.trans_le ht
  have hW := power_width_pos h ht₀
  have hm : 1 ≤ (numPanels M d:ℝ) := by exact_mod_cast ho
  have hm' := hu.trans (Real.rpow_le_self_of_one_le hr.base
    (by linarith only [hd.2.trans_le (min_le_right _ _)]))
  have hp := (mul_pos (mul_pos zero_lt_two (zero_lt_one.trans_le hD)) hW).trans_le hw
  have hc := (power_pos h hd).2.1
  obtain ⟨hq,hcount,htail⟩ :=
    power_count hr.base hm hm' hp hW hc (hr.noise_radius h hs)
  have hcost := power_cost h ht₀ hm hr.base (hR.trans hq)
  refine ⟨ho,hl,ht,?_,hw,hr.small_radius h hs,hR,hcost,hgain,hcount,htail⟩
  rw [mul_div_assoc]
  exact (hr.group_span hs₀).trans (mul_le_mul_of_nonneg_left (hr.length_sq h hd) hs₀.le)

end TetrominoDeposition.Shells.Diameter
