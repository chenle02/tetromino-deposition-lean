/-
Le Chen. The bias bound at one fixed fraction (A1a) from the finite-time
deficit of milestone 4M (`Cell.scoreDeficit`): output site zero, t ≥ 1,
and the envelope √((1+t) log(2+t)) ≤ 2 √(t log(2+t)).
-/
module

public import TetrominoDeposition.Speed.BiasTarget
public import TetrominoDeposition.Cell.DeficitClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed

open Graphical Cell

lemma biasScale_le {t : Time} (ht : 1 ≤ t) :
    biasScale t ≤ 2 * Real.sqrt ((t : ℝ) * Real.log (2 + t)) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hl : 0 ≤ Real.log (2 + (t : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.sqrt (4 * ((t : ℝ) * Real.log (2 + t))) =
      2 * Real.sqrt ((t : ℝ) * Real.log (2 + t)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) ((t : ℝ) * Real.log (2 + t)),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  rw [← h4, biasScale]
  apply Real.sqrt_le_sqrt
  nlinarith

theorem powerBias.{v} : PowerBias.{v} := by
  intro α ha U hU
  obtain ⟨C, hC, h⟩ := scoreDeficit.{v} α ha U hU
  refine ⟨2 * C, by positivity, ?_⟩
  intro S _ P _ N B hc u hu t ht
  obtain ⟨-, h1, h2⟩ := h S P N B hc u hu 0 t
  refine ⟨h1, h2.trans ?_⟩
  calc C * biasScale t ≤ C * (2 * Real.sqrt ((t : ℝ) * Real.log (2 + t))) :=
        mul_le_mul_of_nonneg_left (biasScale_le ht) hC.le
    _ = 2 * C * Real.sqrt ((t : ℝ) * Real.log (2 + t)) := by ring

end TetrominoDeposition.Speed
