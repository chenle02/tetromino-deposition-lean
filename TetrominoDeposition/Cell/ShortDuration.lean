/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceWidth
public import TetrominoDeposition.Cell.TimeAllowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma short_duration (hP : P.Valid) (hl : 0 < l) (hs : l ≤ s) :
    durationFactor P (share*l) ≤ (l/s)^((1:ℝ)/2-P.δ)*durationFactor P s := by
  have hp := hl.trans_le hs
  have hd : 0 < (1:ℝ)/2-P.δ := by linarith [hP.room,hP.hε]
  have hy := hP.hδ
  have hz := hP.hζ
  have h₁ := duration_change hP hp (div_pos hl hp) ((div_le_one hp).mpr hs)
  rw [div_mul_cancel₀ _ hp.ne'] at h₁
  have h₂ := mul_le_of_le_one_left hl.le share_lt.le
  have h₃ := (mul_pos share_pos hl).le
  exact (add_le_add (Real.rpow_le_rpow h₃ h₂ hd.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₃ h₂
      (by positivity : 0 ≤ (1:ℝ)/2+P.δ)) hz.le)).trans h₁.2

lemma loss_multiplier (he : 0 < e) (hE : 0 ≤ E) : 1 ≤ 513*(1+E/e) := by
  linarith [div_nonneg hE he.le]

lemma edge_test_gain (hw : |w| < a) (hy : |y| < a) (he : 0 < e) (hE : 0 ≤ E)
    (ht : 0 < t)
    (hn : edgeDist a w*(e*t^((1:ℝ)/4)) ≤ 285*edgeDist a y*(E+e)) :
    (edgeDist a y)⁻¹ ≤ 513*(1+E/e)*(t^((1:ℝ)/4))⁻¹*(edgeDist a w)⁻¹ := by
  have hw' := edge_pos hw
  have hy' := edge_pos hy
  have hd := mul_pos hy' (show 0 < E+e by positivity)
  field_simp
  linarith

end Chord

end TetrominoDeposition.Cell
