/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailBands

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

structure ChoiceLevel (P : Measure Ω) (F : Ω → ℝ) (B : ℝ → ℝ) (b : Bool)
    (m z q r A : ℝ) : Prop where
  pos : 0 < z
  large : 1 ≤ r
  law : sideMass P F b m z = r^(-q)
  top : nearTop P F B b m z q
  first : r*B z/(3*A) ≤ z

lemma choose_level (hf : Controlled B ε) (hq : 8 ≤ q) (hA : 1 ≤ A)
    (hl : losesMedian P F m q A B) (hc : CeilingLaw P F m q L) :
    ∃ (b : Bool) (z r : ℝ), ChoiceLevel P F B b m z q r A := by
  obtain ⟨b,z,hz,ht,hu⟩ := near_top hf hq hA hl hc
  have hp := zero_lt_one.trans_le hA
  have hq' : 0 < q := by linarith
  have hπ : 0 < sideMass P F b m z := by
    by_contra! h
    have he := le_antisymm h (side_nonneg P F b m z)
    simp only [sideRatio,he,Real.zero_rpow (by positivity : 1/q ≠ 0),mul_zero,zero_div] at ht
    exact (by positivity : 0 < 1/(3*A)).not_ge ht
  obtain ⟨r,hr,hπ',he⟩ := side_inverse hπ (side_one P F b m z) hq'
  refine ⟨b,z,r,hz,hr,hπ',hu,?_⟩
  have hB := zero_lt_one.trans_le (hf.lower z hz)
  have hr' := zero_lt_one.trans_le hr
  rw [sideRatio,he] at ht
  field_simp at ht ⊢
  linarith only [ht]

end Chord

end TetrominoDeposition.Cell
