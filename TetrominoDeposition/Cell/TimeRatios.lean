/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.WidthComparison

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

lemma envelope_ratios (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hst : s ≤ t) :
    let S := heightScale P v a w
    let W := widthScale P v a w
    (s/t)^((1:ℝ)/2+P.δ+P.ε) ≤ S s r/S t r ∧
      S s r/S t r ≤ (s/t)^((1:ℝ)/2-P.δ) ∧ s/t ≤ W s r/W t r ∧ W s r/W t r ≤ S s r/S t r := by
  intro S W
  have ht := hs.trans hst
  have hp := zero_lt_one.trans_le ht
  have hc := div_pos (zero_lt_one.trans_le hs) hp
  have hc' := (div_le_one hp).mpr hst
  have ht' := div_mul_cancel₀ s hp.ne'
  have hh := height_change hP hv he hw ht hr hc hc' (by rw [ht']; exact hs)
  dsimp only at hh
  rw [ht'] at hh
  have hx := zero_lt_one.trans_le (scale_solution hP hv he hw ht hr).1
  have hk : s/t ≤ (s/t)^((1:ℝ)/2+P.δ+P.ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc hc' hP.room
  have hb := compare_widths hv he hw hp hx hc
    ((mul_le_mul_of_nonneg_right hk hx.le).trans hh.1)
  rw [ht'] at hb
  have hu := scale_width_pos hP hv he hw ht hr
  exact ⟨(le_div_iff₀ hx).mpr hh.1,(div_le_iff₀ hx).mpr hh.2,
    (le_div_iff₀ hu).mpr hb.1,(div_le_iff₀ hu).mpr hb.2⟩

end Chord

end TetrominoDeposition.Cell
