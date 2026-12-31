/-
Le Chen. Every physical scale of a common velocity is the inverse scale of that velocity at
positive times, so it has the elementary properties at all ages. The equation of the scale has
one solution. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleCommon

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Cell

open Shells.Variables PhysicalScale

universe u

/-- The scale of S is the inverse scale at positive times. -/
theorem scale_eq_inverse {S : Scales} {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hg : StrictSpeedGain v) (hS : S.Physical v) {t : ℝ} (ht : 0 < t) :
    S.B t = invScale v t := by
  have hB := hS.pos t ht
  have hz : 1/S.B t*kappa v (1/S.B t) = 1/t := by
    have h := hS.inverse t ht
    have hk : kappa v (1/S.B t) = S.B t/t := by rw [eq_div_iff ht.ne',mul_comm]; exact h
    rw [hk]
    field_simp
  rw [invScale,ite_eq_left ht,invArg_eq_of_spec hv hg (one_div_pos.mpr hB) hz,one_div,inv_inv]

theorem scale_props {S : Scales} {v : ℝ → ℝ} (hv : ConvexOn ℝ univ v)
    (hc : Continuous (kappa v)) (hg : StrictSpeedGain v) (hS : S.Physical v) :
    PhysicalScaleProps v S.B := by
  obtain ⟨-,-,-,h₄,-,h₆⟩ := invScale_props hv hc hg
  refine ⟨hS.pos,hS.continuous,hS.mono,?_,hS.inverse,fun s t hs hst => ?_⟩
  · refine h₄.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (scale_eq_inverse hv hg hS ht).symm
  · rw [scale_eq_inverse hv hg hS hs,scale_eq_inverse hv hg hS (hs.trans_le hst)]
    exact h₆ s t hs hst

/-- For a common velocity with strict gain. -/
theorem common_scale_props {α : unitInterval} {S : Scales} {v : ℝ → ℝ}
    (hv : CommonVelocityOn.{u} α v) (hg : StrictSpeedGain v) (hS : S.Physical v) :
    PhysicalScaleProps v S.B :=
  scale_props (commonVelocity_props hv).1 (kappa_continuous (commonVelocity_props hv).2) hg hS

end TetrominoDeposition.Cell
