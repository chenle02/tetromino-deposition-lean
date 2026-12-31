/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.OrderedWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma scale_baseline (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (ht : 1 ≤ T) (hr : 1 ≤ r) :
    T^((1:ℝ)/2-P.δ) * (edgeDist a w)^(-P.τ) ≤ heightScale P v a w T r := by
  let S := heightScale P v a w T r
  have hu := scale_solution hP hv he hw ht hr
  have hT := zero_lt_one.trans_le ht
  have hd : T^((1:ℝ)/2-P.δ) ≤ P.K*durationFactor P T := by
    have hz := hP.hζ
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ P.ζ*T^((1:ℝ)/2+P.δ))).trans
      (le_mul_of_one_le_left (zero_le_one.trans (duration_ge hP ht)) hP.hK)
  have hp := edge_pos hw
  have hf := amplitude_ge hP hw ht
  have h₁ : amplitude P a w T ≤ envelope P v a w T S :=
    le_mul_of_one_le_right (zero_le_one.trans hf)
      (Real.one_le_rpow (le_max_left 1 (width v a T w S)) hP.hε.le)
  have h₂ : envelope P v a w T S ≤ S :=
    (le_mul_of_one_le_left ((zero_le_one.trans hf).trans h₁) hr).trans_eq hu.2.symm
  exact (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hp.le _)).trans (h₁.trans h₂)

lemma scale_floor (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (ht : 1 ≤ T) (hr : 1 ≤ r) :
    T^((1:ℝ)/2-P.δ) ≤ heightScale P v a w T r :=
  (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans ht) _)
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (edge_pos hw)
      (min_le_left _ _) (neg_nonpos.mpr hP.hτ.le))).trans (scale_baseline hP hv he hw ht hr)

end Chord

end TetrominoDeposition.Cell
