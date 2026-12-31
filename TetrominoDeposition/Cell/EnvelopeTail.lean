/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.FourthTail
public import TetrominoDeposition.Cell.ScaleRatiosClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

variable {H : TailParameters} {v : ℝ → ℝ} {w s : ℝ}

lemma envelope_tail (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (ha : 0 < a) (hw : |w| < a) (hs : 1 ≤ s)
    (hq : 8 ≤ q) (ht : admits P X H v a w s q) (hr : 1 ≤ r) :
    powerTail P X q (r^(-q)) (heightScale H v a w s r) := by
  obtain ⟨_,h₁,_,_,_,_,_,h₂⟩ := scaleRatios H hH v hv he a w ha hw s r hs hr
  intro k hk
  have hp := mul_pos (zero_lt_one.trans_le hk) (zero_lt_one.trans_le h₁)
  have hε : H.ε ≤ 1/2 := by linarith [hH.hδ,hH.room]
  refine ((ht _ hp).trans (h₂ k q hk (by linarith))).trans ?_
  have hl := zero_lt_one.trans_le hr
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk (by nlinarith))
    (Real.rpow_nonneg hl.le _)

lemma scale_min (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    heightScale H v a w s 1 ≤ heightScale H v a w s r := by
  have hf := envelope_controlled hH hv he hw hs
  have hh := (root_multiplier hf le_rfl hr).1
  rw [mul_one] at hh
  exact (le_mul_of_one_le_left (zero_le_one.trans (root_exists hf le_rfl).1) hr).trans hh

lemma under_half (hq : 8 ≤ q) (ht : powerTail P X q 1 S) :
    P.real {ω | 2*S < |X ω|} < 1/2 := by
  have hh := ht 2 (by norm_num)
  rw [one_mul] at hh
  refine hh.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1:ℝ)<2) (show -(q/2) < -1 by linarith)).trans_eq ?_)
  rw [Real.rpow_neg_one,one_div]

end Chord

end TetrominoDeposition.Cell
