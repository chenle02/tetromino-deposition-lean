/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionTests
public import TetrominoDeposition.Cell.RangeFactors
public import TetrominoDeposition.Cell.ScaleRatiosClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

lemma compare (ho : RangeOrder h q R A) (hu : |u| < a) (ht : 0 < L)
    (hw : rangeSlope g a u L S R w) :
    envelope h g a w L S ≤ 4*envelope h g a u L S := by
  have he := range_edge_factor ho hu hw
  have hr := ho.period
  have hl : lifted g a w L S ≤ R^6 * lifted g a u L S := by
    have hp : 1 ≤ R^6 := one_le_pow₀ hr
    have h₁ := lifted_one g a u L S
    refine max_le (one_le_mul_of_one_le_of_one_le hp h₁) (hw.2.2.trans ?_)
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity : 0 ≤ R^5)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide : 5 ≤ 6))
        (zero_le_one.trans h₁))
  have hb := zero_lt_one.trans_le (lifted_one g a u L S)
  have hc := zero_lt_one.trans_le (lifted_one g a w L S)
  have hh := Real.rpow_le_rpow hc.le hl ho.valid.hε.le
  rw [Real.mul_rpow (by positivity) hb.le] at hh
  have hf := hh.trans (mul_le_mul_of_nonneg_right ho.width (by positivity))
  have hk := zero_lt_one.trans_le ho.valid.hK
  have hz := ho.valid.hζ
  have hd := edge_pos hu
  have hn : 0 ≤ h.K * durationFactor h L := by unfold durationFactor; positivity
  rw [envelope_form,envelope_form]
  unfold amplitude
  have hi := mul_le_mul (mul_le_mul_of_nonneg_left he hn) hf (by positivity) (by positivity)
  linarith only [hi]

end Junction

end TetrominoDeposition.Cell
