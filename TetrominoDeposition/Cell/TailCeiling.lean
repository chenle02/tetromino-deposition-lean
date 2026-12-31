/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailCompetition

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

def CeilingLaw (P : Measure Ω) (F : Ω → ℝ) (m q L : ℝ) :=
  ∀ b : Bool, ∀ x : ℝ, 0 < x → x*(sideMass P F b m x)^(1/(4*q)) ≤ L

lemma ceiling_law (hq : 0 < q) (hD : 0 < D) (hY : 0 < Y)
    (hm : |m-c| ≤ 2*Y)
    (he : ∀ x : ℝ, 0 < x → P.real {ω | x < |F ω-c|} ≤ (D*Y/x)^(4*q)) :
    CeilingLaw P F m q ((4+2*D)*Y) := by
  intro b x hx
  have hp := side_nonneg P F b m x
  by_cases h : x ≤ 4*Y
  · have hh := Real.rpow_le_one hp (side_one P F b m x)
      (by positivity : (0:ℝ) ≤ 1/(4*q))
    exact (mul_le_of_le_one_right hx.le hh).trans (by nlinarith)
  have hl : sideMass P F b m x ≤ P.real {ω | x/2 < |F ω-c|} := by
    refine measureReal_mono ?_
    intro ω hω
    change x < fromMedian b m (F ω) at hω
    change x/2 < |F ω-c|
    have hb := hω.trans_le (side_abs b m (F ω))
    have ht := abs_sub_le (F ω) c m
    rw [abs_sub_comm c] at ht
    linarith
  have hu := Real.rpow_le_rpow hp (hl.trans (he (x/2) (by positivity)))
    (by positivity : (0:ℝ) ≤ 1/(4*q))
  rw [cancel_root (by positivity) (by positivity)] at hu
  refine (mul_le_mul_of_nonneg_left hu hx.le).trans ?_
  field_simp
  nlinarith

end Chord

end TetrominoDeposition.Cell
