/-
Le Chen. T:exit-up. Numerical slack common to curvature and inversion.
-/
module

public import TetrominoDeposition.Later.ExitUp.SplitTarget
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TetrominoDeposition.Later.Crossover.Parts

theorem window_real : (exitWindow : ℝ) = 1 / 400 := by
  norm_num [exitWindow]

theorem window_pos : 0 < exitWindow := by
  norm_num [exitWindow]

theorem slope_lower : (13 : ℝ) / 100 < exitSlope := by
  have hs : (17 : ℝ) / 10 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  unfold exitSlope
  rw [lt_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
  linarith only [hs, Real.pi_lt_d2]

theorem slope_pos : 0 < exitSlope := by linarith only [slope_lower]

end TetrominoDeposition.Later.Crossover.Parts
