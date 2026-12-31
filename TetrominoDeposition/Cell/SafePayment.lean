/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.PaymentLimit
public import TetrominoDeposition.Cell.GridComparisonClosure
public import TetrominoDeposition.Cell.SafePrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

def paysIn (N : Ω → Counts) (B : Ω → Bits) (T : Time) (y : ℤ) (u b δ : ℝ) (r m q : ℕ) :=
  {ω | margin y u b δ (packet T q (N ω) (B ω)) ∧
    nearChange y u r (keepOrdinary (packet T q (N ω) (B ω))) ∧ smallWindows (N ω) T r m}

lemma pay_safe (h : MarkedClocks α P N B) (hT : 2 ≤ T)
    (hy : 1 ≤ y) (u b : ℝ) (hd : 0 < δ) (r m q : ℕ) :
    δ * pairFactor α (sliceWidth T) m * P.real (paysIn N B T y u b δ r m q) ≤
      (∫ ω, safeGain y u b T q (N ω) (B ω) ∂P) + δ * P.real (someExit y u T N B q) := by
  have hx := ((gridGain T hT).2.2 (-q:ℤ) (2*q+2) α Ω P N B h y hy u b δ r m).2.2
  obtain ⟨hi,hn⟩ := safe_properties h T hy u b q
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hx hd.le).trans (price_indicator _ hi hn hd _ _ ?_)
  intro ω hw he
  have hg : ¬exits (runPair y u b) T q (N ω) (B ω) := fun hh => he ⟨b,hh⟩
  rw [safeGain,ite_eq_right hg,le_sub_iff_add_le,add_comm]
  exact hw

lemma pay_line (h : MarkedClocks α P N B) (hT : 2 ≤ T)
    (hy : 1 ≤ y) (u b : ℝ) (hd : 0 < δ) (r m : ℕ) {A : Set Ω}
    (he : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ q : ℕ in atTop, ω ∈ paysIn N B T y u b δ r m q) :
    δ * pairFactor α (sliceWidth T) m * P.real A ≤
      hinge P N B T (y+1) u b - hinge P N B T y u b := by
  have hl := (safe_limit h T hy u b).add ((exit_prob h T y u).const_mul δ)
  rw [mul_zero,add_zero] at hl
  exact payment_limit (mul_nonneg hd.le (pair_nonneg _ _ _)) hl he
    (pay_safe h hT hy u b hd r m)

end Competition

end TetrominoDeposition.Cell
