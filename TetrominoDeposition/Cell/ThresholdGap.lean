/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ParentMean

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

lemma side_gap (b : Bool) (m x y : ℝ) :
    fromMedian b m x-fromMedian b m y ≤ |x-y| := by
  cases b
  · simp only [fromMedian,Bool.false_eq_true,ite_false]
    linarith only [neg_le_abs (x-y)]
  simp only [fromMedian,ite_true]
  linarith only [le_abs_self (x-y)]

lemma first_gap (hh : H < z/q) (hx : rampTail b m z q x ≠ 0)
    (hy : ¬ (1-2/q)*z < fromMedian b m y) : H < |x-y| := by
  have hx' : (1-1/q)*z < fromMedian b m x := lt_of_not_ge (fun he => hx (ramp_off he))
  have he : (1-1/q)*z - (1-2/q)*z = z/q := by ring
  linarith only [hx',le_of_not_gt hy,he,hh,side_gap b m x y]

lemma third_gap (hh : H < z/q) (hx : fromMedian b m x ≤ (1-3/q)*z)
    (hy : (1-2/q)*z < fromMedian b m y) : H < |x-y| := by
  have he : (1-2/q)*z - (1-3/q)*z = z/q := by ring
  rw [abs_sub_comm]
  linarith only [hx,hy,he,hh,side_gap b m y x]

def gapEvent (F : Ω → ℝ) (Y : Ω × Ω → ℝ) (H : ℝ) :=
  {p : Ω × Ω | H < |F p.1-Y p|}

def gapHit (F : Ω → ℝ) (Y : Ω × Ω → ℝ) (H : ℝ) :=
  (gapEvent F Y H).indicator fun _ => (1:ℝ)

omit [MeasurableSpace Ω] in
lemma gap_nonneg (F : Ω → ℝ) (Y : Ω × Ω → ℝ) (H : ℝ) (p : Ω × Ω) :
    0 ≤ gapHit F Y H p :=
  indicator_nonneg (fun _ _ => zero_le_one) _

end Chord

end TetrominoDeposition.Cell
