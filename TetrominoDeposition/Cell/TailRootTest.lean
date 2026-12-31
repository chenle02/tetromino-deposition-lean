/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailSelection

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

lemma dilate_level (hA : 1 ≤ A) (he : ε ≤ 1/2) :
    3*A*(10*A^2)^ε ≤ 10*A^2 := by
  have hp := zero_lt_one.trans_le hA
  have hh : 1 ≤ 10*A^2 := by nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hh he) (by positivity : 0 ≤ 3*A)) ?_
  rw [← Real.sqrt_eq_rpow]
  have ht : 3*A ≤ Real.sqrt (10*A^2) := by
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq
    (Real.mul_self_sqrt (by positivity))

omit [IsProbabilityMeasure P] in
lemma ChoiceLevel.second (hs : ChoiceLevel P F B b m z q r A)
    (hf : Controlled B ε) (he : ε ≤ 1/2) (hA : 1 ≤ A) :
    rootAt B r/(10*A^2) ≤ z := by
  have hr := zero_lt_one.trans_le hs.large
  have hp := zero_lt_one.trans_le hA
  obtain ⟨ht,h₀⟩ := root_exists hf hs.large
  have hz := hs.pos
  rw [div_le_iff₀ (by positivity),mul_comm z]
  apply root_test hf hr (zero_lt_one.trans_le ht) h₀.le (by positivity)
  have h₁ := hf.growth z (10*A^2) hz (by nlinarith)
  have h₂ := (div_le_iff₀ (by positivity : 0 < 3*A)).mp hs.first
  refine (mul_le_mul_of_nonneg_left h₁ hr.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg
    (by positivity : 0 ≤ 10*A^2) ε),mul_le_mul_of_nonneg_right (dilate_level hA he) hz.le]

end Chord

end TetrominoDeposition.Cell
