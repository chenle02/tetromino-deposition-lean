/-
Le Chen.
-/
module

public import TetrominoDeposition.Speed.SpeedLipschitzTarget
public import TetrominoDeposition.Cell.ReachClosure
public import TetrominoDeposition.Speed.InvarianceAssembly

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed

open Ages Cell

theorem speedLipschitz.{v} : SpeedLipschitz.{v} := by
  intro Ω _ X u w
  have hv := (cellReach.{v}.2 X.α X.pos Ω X.law X.N X.B X.clocks).2.1 (u / X.d) (w / X.d)
  have hd : 0 < X.d := Real.sqrt_pos.mpr X.pos
  have hdd : X.d * X.d = (X.α : ℝ) := Real.mul_self_sqrt X.pos.le
  rw [← sub_div, abs_div, abs_of_pos hd] at hv
  simp only [Diagram.speed, sub_sub_sub_cancel_right]
  rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc _ ≤ (X.α : ℝ) * (|u - w| / X.d) := hv
    _ = |u - w| * X.d := by rw [← hdd]; field_simp

/-- L:power-invariant, unconditionally. -/
theorem stationaryGradients.{w} : StationaryGradients.{w} :=
  stationaryGradients_of_lipschitz speedLipschitz

end TetrominoDeposition.Speed
