/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.HeightOrder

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

lemma compare_widths (hv : ConvexOn ℝ univ v) (he : ∀ x, v (-x) = v x)
    (hw : |w| < a) (ht : 0 < t) (hx : 0 < x) (hc : 0 < c)
    (hcx : c*x ≤ y) :
    c*width v a t w x ≤ width v a (c*t) w y ∧
    width v a (c*t) w y ≤ (y/x)*width v a t w x := by
  have hp := (mul_pos hc hx).trans_le hcx
  have hb := div_pos hp hx
  constructor
  · rw [← width_scale hv he hw ht hx hc]
    exact width_mono hv he hw (mul_pos hc ht) (mul_pos hc hx) le_rfl hcx
  rw [← width_scale hv he hw ht hx hb,div_mul_cancel₀ _ hx.ne']
  exact width_mono hv he hw (mul_pos hc ht) hp
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr hcx) ht.le) le_rfl

lemma scale_width_pos (hP : P.Valid) (hv : ConvexOn ℝ univ v) (he : ∀ x, v (-x) = v x)
    (hw : |w| < a) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    0 < widthScale P v a w s r := by
  have hx := zero_lt_one.trans_le (scale_solution hP hv he hw hs hr).1
  exact (div_pos hx ((abs_nonneg w).trans_lt hw)).trans_le
    (width_lower hv he hw (zero_lt_one.trans_le hs) hx)

end Chord

end TetrominoDeposition.Cell
