/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.MissUnion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

lemma connection_error_limit {d δ β : ℝ} (h : δ < d*β) :
    Tendsto (connectionError δ d β) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _
    (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := hh.const_mul (δ * Real.exp d)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun T => ?_)
  simp only [comp_apply,Real.rpow_one,connectionError,sub_eq_add_neg d ((d*β-δ)*T),
    Real.exp_add,neg_mul]
  ring

lemma reserve_tends (β : ℝ) : Tendsto (reserveTime β) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_self_add) tendsto_natCast_atTop_atTop

end TetrominoDeposition.Cell
