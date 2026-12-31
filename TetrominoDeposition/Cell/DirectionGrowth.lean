module

public import TetrominoDeposition.Cell.DirectionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

/-- Only the downstream wrapper uses the power ratios. -/
lemma grows {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) : Tendsto S.B atTop atTop := by
  have ht := zero_lt_one.trans_le h.t₀_ge
  have hr := zero_lt_one.trans_le h.R_ge
  have hb := h.pos _ ht
  have hd : Tendsto (fun t : ℝ => t / S.t₀) atTop atTop :=
    tendsto_id.atTop_div_const ht
  have hh : Tendsto (fun t : ℝ => (t/S.t₀)^S.a / S.R * S.B S.t₀) atTop atTop :=
    (((tendsto_rpow_atTop h.a_pos).comp hd).atTop_div_const hr).atTop_mul_const hb
  refine tendsto_atTop_mono' _ ?_ hh
  filter_upwards [eventually_ge_atTop S.t₀] with t hle
  exact (le_div_iff₀ hb).mp (h.ratios S.t₀ t le_rfl hle).1

end TetrominoDeposition.Cell.Direction
