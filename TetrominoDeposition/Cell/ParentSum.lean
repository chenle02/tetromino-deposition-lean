/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ParentPrice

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

lemma price_sum (hD : 1 ≤ D) (hA : 1 ≤ A) (hR : A ≤ R) (hj : (j:ℝ) ≤ R)
    (hπ : 0 < π) (hY : 0 < Y) (hW : 0 < W)
    (he : (j:ℝ)*Y*W*A^600 ≤ 4*S^2) :
    (j:ℝ)*secondCost D R A Y W S π ≤ rampCost D*A^(-(590:ℝ))*S^2*π := by
  have hh := parent_power hA hY hW he
  have ht := parent_spill hA hR hj
  have ha := zero_lt_one.trans_le hA
  have hp := (first_cost hD).1
  unfold secondCost
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ firstCost D*π),
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ S^2*π),
    mul_le_mul_of_nonneg_right (first_cost hD).2 (by positivity : 0 ≤ A^(-(590:ℝ))*S^2*π)]

omit [IsProbabilityMeasure P] in
lemma shift_total {L₀ : ℕ → Ω → ℝ} (hD : 1 ≤ D) (hA : 1 ≤ A)
    (hR : A ≤ R) (hj : (j:ℝ) ≤ R) (hπ : 0 < π) (hY : 0 < Y) (hW : 0 < W)
    (he : (j:ℝ)*Y*W*A^600 ≤ 4*S^2)
    (hu : ∀ i < j,
      (∫ ω, |G ω-L₀ i ω| ∂P) = 2*((∫ ω, max (G ω) (L₀ i ω) ∂P)-(∫ ω, G ω ∂P)) ∧
      (∫ ω, |G ω-L₀ i ω| ∂P) ≤ firstCost D*A*W*π ∧
      (∫ ω, (G ω-L₀ i ω)^2 ∂P) ≤ secondCost D R A Y W S π) :
    shiftRamp P G L₀ j A π (rampCost D) S W := by
  have ha := zero_lt_one.trans_le hA
  constructor
  · intro i hi
    have hc : firstCost D ≤ rampCost D := by linarith [(first_cost hD).1,(first_cost hD).2]
    exact ⟨(hu i hi).1,(hu i hi).2.1.trans (by gcongr)⟩
  have h := Finset.sum_le_sum (s:=Finset.range j)
    (fun i hi => (hu i (Finset.mem_range.mp hi)).2.2)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact h.trans (price_sum hD hA hR hj hπ hY hW he)

end Chord

end TetrominoDeposition.Cell
