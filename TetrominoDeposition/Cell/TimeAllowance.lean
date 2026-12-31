/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s t w x y z r ε δ τ q k c : ℝ} {P : TailParameters}
  {F : ℝ → ℝ}

lemma duration_ge (hP : P.Valid) (hs : 1 ≤ s) : 1 ≤ durationFactor P s := by
  have hd : 0 < (1:ℝ)/2-P.δ := by linarith [hP.hε,hP.room]
  exact (Real.one_le_rpow hs hd.le).trans (le_add_of_nonneg_right
    (mul_nonneg hP.hζ.le (Real.rpow_nonneg (zero_le_one.trans hs) _)))

lemma duration_change (hP : P.Valid) (hs : 0 < s)
    (hc : 0 < c) (hc' : c ≤ 1) :
    c^((1:ℝ)/2+P.δ)*durationFactor P s ≤ durationFactor P (c*s) ∧
    durationFactor P (c*s) ≤ c^((1:ℝ)/2-P.δ)*durationFactor P s := by
  have he : c^((1:ℝ)/2+P.δ) ≤ c^((1:ℝ)/2-P.δ) :=
    Real.rpow_le_rpow_of_exponent_ge hc hc' (by linarith [hP.hδ])
  have ha := mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hs ((1:ℝ)/2-P.δ)).le
  have hb := mul_le_mul_of_nonneg_right he (mul_nonneg hP.hζ.le
    (Real.rpow_pos_of_pos hs ((1:ℝ)/2+P.δ)).le)
  unfold durationFactor
  rw [Real.mul_rpow hc.le hs.le,Real.mul_rpow hc.le hs.le]
  constructor <;> linarith

def amplitude (P : TailParameters) (a w s : ℝ) :=
  P.K * durationFactor P s * (edgeDist a w)^(-P.τ)

lemma amplitude_ge (hP : P.Valid) (hw : |w| < a) (hs : 1 ≤ s) :
    1 ≤ amplitude P a w s :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hP.hK (duration_ge hP hs))
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_min zero_lt_one (sub_pos.mpr hw))
      (min_le_left _ _) (neg_nonpos.mpr hP.hτ.le))

end Chord

end TetrominoDeposition.Cell
