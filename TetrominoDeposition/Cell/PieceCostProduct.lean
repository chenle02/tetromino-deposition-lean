/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PenaltyFactors
public import TetrominoDeposition.Cell.EnvelopeGrowth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma envelope_nonneg (hP : P.Valid) (hw : |w| < a) (hs : 0 < s) (v : ℝ → ℝ) (e : ℝ) :
    0 ≤ envelope P v a w s e := by
  have hd := edge_pos hw
  have hk := zero_lt_one.trans_le hP.hK
  have hz := hP.hζ
  have hu := zero_lt_one.trans_le (lifted_one v a w s e)
  rw [envelope_form]
  unfold amplitude durationFactor
  positivity

lemma piece_product (hP : P.Valid) (hw : |w| < a) (hy : |y| < a)
    (hl : 0 < l) (hs : l ≤ s) (he : 0 < e) (hE : 0 ≤ E)
    (hn : edgeDist a w*pieceTolerance s e l ≤ 285*edgeDist a y*(E+e))
    (hd : width v a (share*l) y (share*pieceTolerance s e l) ≤ 513*(1+E/e)*width v a s w e) :
    let t := l/s
    let F := 513*(1+E/e)
    let h := pieceTolerance s e l
    envelope P v a y (share*l) (share*h) ≤
      F^(P.τ+P.ε)*t^(((1:ℝ)/2-P.δ)+(-P.τ/4))*envelope P v a w s e := by
  intro t F h
  have hp := hl.trans_le hs
  have ht := div_pos hl hp
  have hf := zero_lt_one.trans_le (loss_multiplier he hE)
  have h₁ := short_duration hP hl hs
  have h₂ := edge_factor hP hw hy he hE ht hn
  have h₃ := width_factor hP he hE hd
  have hk := zero_lt_one.trans_le hP.hK
  have hz := hP.hζ
  have hx := edge_pos hw
  have hu := edge_pos hy
  have hz' : 0 ≤ durationFactor P s := by unfold durationFactor; positivity
  have hq := zero_lt_one.trans_le (lifted_one v a y (share*l) (share*h))
  have hn' := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hk.le) h₂
    (Real.rpow_nonneg hu.le _) (by positivity)) h₃
    (Real.rpow_nonneg hq.le _) (by positivity)
  unfold F t h
  rw [envelope_form,envelope_form,Real.rpow_add hf,Real.rpow_add ht]
  unfold amplitude
  exact hn'.trans_eq (by ring)

end Chord

end TetrominoDeposition.Cell
