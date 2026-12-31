/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampMovement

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

lemma ramp_off (h : fromMedian b m x ≤ (1-1/q)*z) :
    rampTail b m z q x = 0 := by
  simp only [rampTail,max_eq_right (sub_nonpos.mpr h),neg_zero,ite_self]

lemma ramp_open (hz : 0 < z) (hq : 8 ≤ q) : 0 ≤ (1-1/q)*z := by
  have ht : 0 < q := by linarith
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one ht).mpr (by linarith))) hz.le

lemma ramp_dom (b : Bool) (m x : ℝ) (hz : 0 < z) (hq : 8 ≤ q) :
    |rampTail b m z q x| ≤ |x-m| := by
  have h : rampTail b m z q m = 0 := ramp_off (by
    simpa [fromMedian] using ramp_open hz hq)
  simpa only [h,sub_zero] using ramp_short b m z q x m

lemma ramp_from_level (hz : 0 < z) (hq : 8 ≤ q) (h : z < fromMedian b m x) :
    (z/q)^2 ≤ (rampTail b m z q x)^2 := by
  have hp : 0 < q := by linarith
  have h₁ : z/q ≤ max (fromMedian b m x-(1-1/q)*z) 0 := by
    exact le_max_of_le_left (by rw [show z/q = 1/q*z by ring]; linarith)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  unfold rampTail
  dsimp only
  split
  · exact h₂
  simpa only [neg_sq] using h₂

end Chord

end TetrominoDeposition.Cell
