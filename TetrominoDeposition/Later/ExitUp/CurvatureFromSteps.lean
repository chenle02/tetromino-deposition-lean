/-
Le Chen. Initial curvature and strict increase in T:exit-up.
-/
module

public import TetrominoDeposition.Later.ExitUp.Curvature.Comparison

@[expose] public section
set_option autoImplicit false
open Set
open scoped NNReal

namespace TetrominoDeposition.Later.Crossover.Parts

open Curvature

theorem curvatureFromSteps : CurvatureFromSteps := by
  intro F D h hr
  constructor
  · intro s hs t ht hst
    have sp := NNReal.coe_pos.mpr hs.1
    have tp := NNReal.coe_pos.mpr ht.1
    have last := NNReal.coe_le_coe.mpr ht.2
    rw [window_real] at last
    have strict := strict_aux sp (NNReal.coe_lt_coe.mpr hst) last
      (single h hr hs.2) (cubic h hr hst.le ht.2)
    rw [varianceRatio, varianceRatio, ite_eq_right hs.1.ne', ite_eq_right ht.1.ne',
      div_lt_div_iff₀ sp tp]
    unfold Curvature.residual at strict
    linarith only [strict]
  · intro s hs
    have sp := NNReal.coe_pos.mpr hs.1
    have e : varianceRatio F s - 1 - exitSlope * s = Curvature.residual F s / s := by
      rw [varianceRatio, ite_eq_right hs.1.ne']
      unfold Curvature.residual
      field_simp
    rw [e, abs_div, abs_of_pos sp, div_le_iff₀ sp]
    exact (single h hr hs.2).trans_eq (by ring)

end TetrominoDeposition.Later.Crossover.Parts
