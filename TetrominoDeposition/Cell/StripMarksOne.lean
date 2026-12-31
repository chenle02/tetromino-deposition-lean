/-
Le Chen. Marks in independent children at fixed parent exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMarksRate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMarks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n r : ℕ} {A S : ℝ} {D : Fin n → ℤ → Ω → ℝ}

lemma square_tail {Y : Ω → ℝ} {b t : ℝ} (hm : Measurable Y)
    (hb : ∀ᵐ ω ∂P, |Y ω| ≤ b) (ht : 0 ≤ t) :
    t^2 * P.real {ω | t < |Y ω|} ≤ ∫ ω, Y ω ^ 2 ∂P := by
  have hi : Integrable (fun ω => Y ω ^ 2) P := by
    apply (integrable_const (b^2)).mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (Y ω)) hi (t^2))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
  intro ω hω
  change t^2 ≤ Y ω ^ 2
  exact (pow_le_pow_left₀ ht (le_of_lt hω) 2).trans_eq (sq_abs _)

lemma one_mark (ha : 0 < A) (hs : 0 < S) (hr : A^300 ≤ 2*(r:ℝ)+1)
    {i : Fin n} {k : ℤ} (hm : Measurable (D i k))
    (hb : ∀ᵐ ω ∂P, |D i k ω| ≤ 4*(A^2*S))
    (hd : (∫ ω, D i k ω ^ 2 ∂P) ≤ 4*(A^2*S)^2 / (2*(r:ℝ)+1)) :
    MeasurableSet (stripMark D A S i k) ∧ P.real (stripMark D A S i k) ≤ 4*A^(-(256:ℝ)) := by
  refine ⟨measurableSet_lt measurable_const (continuous_abs.measurable.comp hm),?_⟩
  have ht : 0 < A^(-(20:ℝ))*S := by positivity
  exact le_of_mul_le_mul_left ((square_tail hm hb ht.le).trans
    (hd.trans (rate ha hs hr))) (pow_pos ht 2)

end StripMarks

end TetrominoDeposition.Cell
