/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.MedianRampsTarget
public import TetrominoDeposition.Cell.ResampleAndTranslateClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma root_cancel (hx : 0 ≤ x) (hq : 0 < q) : (x^(1/q))^q = x := by
  rw [← Real.rpow_mul hx,div_mul_cancel₀ _ hq.ne',Real.rpow_one]

lemma cancel_root (hx : 0 ≤ x) (hq : 0 < q) : (x^q)^(1/q) = x := by
  rw [← Real.rpow_mul hx,mul_one_div_cancel hq.ne',Real.rpow_one]

lemma side_nonneg (P : Measure Ω) (F : Ω → ℝ) (b : Bool) (m z : ℝ) :
    0 ≤ sideMass P F b m z := measureReal_nonneg

lemma side_one (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → ℝ)
    (b : Bool) (m z : ℝ) : sideMass P F b m z ≤ 1 := measureReal_le_one

lemma side_abs (b : Bool) (m x : ℝ) : fromMedian b m x ≤ |x-m| := by
  cases b
  · simpa [fromMedian,neg_sub] using neg_le_abs (x-m)
  exact le_abs_self _

lemma side_inverse (hπ : 0 < π) (h₁ : π ≤ 1) (hq : 0 < q) :
    ∃ r : ℝ, 1 ≤ r ∧ π = r^(-q) ∧ π^(1/q) = r⁻¹ := by
  refine ⟨(π^(1/q))⁻¹,?_,?_,by rw [inv_inv]⟩
  · exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hπ.le h₁ (by positivity))
  rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    root_cancel hπ.le hq]

end Chord

end TetrominoDeposition.Cell
