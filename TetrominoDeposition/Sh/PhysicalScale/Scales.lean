/-
Le Chen. T:sh-order, II. Choose both strict powers after the fixed-dilation drop. Adapted
from Sh.UprightRatiosProofScales. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Data
public import TetrominoDeposition.Cell.PhysicalScaleDropUpper
public import TetrominoDeposition.Cell.CommonOrderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

open Shells.Variables

theorem choose_scale.{u} {g B : ℝ → ℝ} (data : Data.{u} g B) (hd : Cell.StrictDrop B) :
    ∃ S : Scales, S.Physical g := by
  have hB := data.scale
  obtain ⟨a,c,t₀,ha,hc,ht₀,hl⟩ := data.lower
  obtain ⟨J,hJ,θ,hθ,hθ₁,t₁,hstep⟩ := hd
  obtain ⟨b,U,t₂,hb,hb',hU,_,hu⟩ :=
    Cell.PhysicalScaleDrop.upper_power_ratio_of_drop
      (u := fun s : ℝ => B s ^ 2 / s) (fun s => rfl) hB.1
      (Cell.PhysicalScaleDrop.u_antitone_of_sqrt_ratio hB.1 hB.2.2.2.2.2)
      hJ hθ hθ₁ hstep
  let r := max t₀ t₂
  let R := max (1/c) U
  have hr : t₀ ≤ r := le_max_left _ _
  have hR : 1 ≤ R := hU.trans (le_max_right _ _)
  have hR' : 0 < R := one_pos.trans_le hR
  have hRc : 1 ≤ c * R := (div_le_iff₀' hc).mp (le_max_left _ _)
  refine ⟨⟨B,r,min a (b/2),b,R⟩,
    ⟨ht₀.trans hr,lt_min ha (half_pos hb),(min_le_right _ _).trans_lt (half_lt_self hb),
      hb',hR,hB.1,hB.2.2.2.2.1,hB.2.2.1,hB.2.1,?_⟩⟩
  intro s t hst ht
  change r ≤ s at hst
  have hs' := hr.trans hst
  have hs₀ : 0 < s := one_pos.trans_le (ht₀.trans hs')
  have H : 1 ≤ t/s := (one_le_div hs₀).mpr ht
  have ht' : t₂ ≤ s := (le_max_right _ _).trans hst
  refine ⟨?_,(hu s t ht' ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (zero_le_one.trans H) _)),hB.2.2.2.2.2 s t hs₀ ht⟩
  change (t/s)^min a (b/2) / R ≤ B t / B s
  refine le_trans ?_ (hl s t hs' ht)
  rw [div_le_iff₀ hR']
  calc
    _ ≤ (t/s)^a := Real.rpow_le_rpow_of_exponent_le H (min_le_left _ _)
    _ ≤ (t/s)^a * (c * R) := le_mul_of_one_le_right
      (Real.rpow_nonneg (zero_le_one.trans H) _) hRc
    _ = _ := by ring

end TetrominoDeposition.Sh.PhysicalScale
