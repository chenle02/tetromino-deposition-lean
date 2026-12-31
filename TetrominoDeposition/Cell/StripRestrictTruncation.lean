/-
Le Chen. Restriction of retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRestrictRates
public import TetrominoDeposition.Cell.StripRestrictExcess

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripRestrict

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A F E : Set Ω} {w D : Ω → ℝ} {B S R π C : ℝ}

/-- The sum of the replacement excesses, at the scale of the full ramp. -/
lemma truncation {ι : Type} {J : Finset ι} (hB : 0 ≤ B)
    (hb : B ≤ 2*S) (hR : 1 ≤ R) (hp : 0 ≤ π) (hc : 1 ≤ C)
    (hj : (J.card:ℝ) ≤ 3*R^12) (Δ : ι → Ω → ℝ)
    (hd : ∀ i ∈ J, Integrable (Δ i) P ∧ excessMoments P (Δ i) B R π C S) :
    (∑ i ∈ J, 8*B * ∫ ω, max (|Δ i ω|-B) 0 ∂P) ≤
      48*C*R^(-(7988:ℝ))*S^2*π := by
  have hs : 0 ≤ S := by linarith
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hr : 0 < R := zero_lt_one.trans_le hR
  refine le_trans (retained_sum hR hj (T:=16*C*S^2*π) (by positivity)
    (show (12:ℝ) + -8000 = -7988 by norm_num) ?_) (le_of_eq (by ring))
  intro i hi
  obtain ⟨hi',he⟩ := hd i hi
  calc
    _ ≤ 8*B * (C*R^(-(8000:ℝ))*S*π) :=
      mul_le_mul_of_nonneg_left (excess hB hi' he) (by positivity)
    _ ≤ 8*(2*S) * (C*R^(-(8000:ℝ))*S*π) :=
      mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    _ = _ := by ring

end StripRestrict

end TetrominoDeposition.Cell
