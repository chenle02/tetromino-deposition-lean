/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.EnvelopeGrowth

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

lemma amplitude_change (hP : P.Valid) (hw : |w| < a) (hs : 0 < s)
    (hc : 0 < c) (hc' : c ≤ 1) :
    c^((1:ℝ)/2+P.δ)*amplitude P a w s ≤ amplitude P a w (c*s) ∧
    amplitude P a w (c*s) ≤ c^((1:ℝ)/2-P.δ)*amplitude P a w s := by
  have hk := zero_le_one.trans hP.hK
  have hp := (Real.rpow_pos_of_pos (edge_pos hw) (-P.τ)).le
  obtain ⟨hl,hr⟩ := duration_change hP hs hc hc'
  unfold amplitude
  constructor
  · linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hk) hp]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hk) hp]

lemma envelope_drop (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (hs : 1 ≤ s) (hx : 0 < x)
    (hc : 0 < c) (hc' : c ≤ 1) (hy : c*x ≤ y) :
    c^((1:ℝ)/2+P.δ+P.ε)*envelope P v a w s x ≤ envelope P v a w (c*s) y := by
  have ht := zero_lt_one.trans_le hs
  have hl := (amplitude_change hP hw ht hc hc').1
  have hr := lifted_down hv he hw ht hx hc hc' hy
  have hp := zero_le_one.trans (lifted_one v a w s x)
  have hf := Real.rpow_le_rpow (mul_nonneg hc.le hp) hr hP.hε.le
  have h₁ := zero_le_one.trans (amplitude_ge hP hw hs)
  have h₂ := (mul_nonneg (Real.rpow_pos_of_pos hc _).le h₁).trans hl
  have hh := mul_le_mul hl hf (Real.rpow_nonneg (mul_nonneg hc.le hp) _) h₂
  rw [Real.mul_rpow hc.le hp] at hh
  simp only [envelope_form]
  rw [Real.rpow_add hc]
  linarith

lemma envelope_shrink (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (hs : 1 ≤ s)
    (hc : 0 < c) (hc' : c ≤ 1) (hy : 0 < y) (hy' : y ≤ x) :
    envelope P v a w (c*s) y ≤ c^((1:ℝ)/2-P.δ)*envelope P v a w s x := by
  have ht := zero_lt_one.trans_le hs
  have hl := (amplitude_change hP hw ht hc hc').2
  have hp := zero_le_one.trans (lifted_one v a w (c*s) y)
  have hr := lifted_mono hv he hw (mul_pos hc ht) hy (mul_le_of_le_one_left ht.le hc') hy'
  have hf := Real.rpow_le_rpow hp hr hP.hε.le
  have h₁ := zero_le_one.trans (amplitude_ge hP hw hs)
  have hh := mul_le_mul hl hf (Real.rpow_nonneg hp _)
    (mul_nonneg (Real.rpow_pos_of_pos hc _).le h₁)
  simp only [envelope_form]
  linarith

end Chord

end TetrominoDeposition.Cell
