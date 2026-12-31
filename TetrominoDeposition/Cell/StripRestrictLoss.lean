/-
Le Chen. Restriction of retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRestrictRates
public import TetrominoDeposition.Cell.StripRestrictVisit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripRestrict

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A F E : Set Ω} {w D : Ω → ℝ} {B S R π C : ℝ}

/-- The exceptional charge for one weighted visit needs no independence. -/
lemma loss (hB : 0 ≤ B) (hb : B ≤ 2*S) (hR : 1 ≤ R)
    (hp : 0 ≤ π) (hc : 1 ≤ C) (ha : NullMeasurableSet A P)
    (hr : NullMeasurableSet F P) (hr' : P.real F ≤ R^(-(12000:ℝ))*π)
    (he : NullMeasurableSet E P) (hw : AEMeasurable w P)
    (hf : ∀ᵐ ω ∂P, w ω = 0 ∨ w ω = 1)
    (hx : P.real {ω | w ω = 1 ∧ ω ∉ A} ≤ C*R^(-(10000:ℝ))*π)
    (hd : Integrable D P) (hd' : ∀ᵐ ω ∂P, |D ω| ≤ 4*B) :
    2*B * (∫ ω in (A \ F)ᶜ, E.indicator (fun x => w x * |D x|) ω ∂P) ≤
      32*(C+1)*S^2*π * R^(-(10000:ℝ)) := by
  have hs : 0 ≤ S := by linarith
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have ht := (visit_loss ha hr he hw hf hd hB hd').trans
    (mul_le_mul_of_nonneg_right (range_rate hR hp hx hr') (by positivity))
  calc
    _ ≤ 2*B * ((C+1)*R^(-(10000:ℝ))*π * (4*B)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ 2*(2*S) * ((C+1)*R^(-(10000:ℝ))*π * (4*(2*S))) := by gcongr
    _ = _ := by ring

end StripRestrict

end TetrominoDeposition.Cell
