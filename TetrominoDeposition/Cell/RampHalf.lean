/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampSupport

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

lemma ramp_half (hm : isMedian P F m) (b : Bool)
    (hz : 0 < z) (hq : 8 ≤ q) :
    1/2 ≤ P.real {ω | (rampTail b m z q ∘ F) ω = 0} := by
  cases b
  · refine hm.2.trans (measureReal_mono ?_)
    intro ω hω
    exact ramp_off ((sub_nonpos.mpr (show m ≤ F ω from hω)).trans (ramp_open hz hq))
  refine hm.1.trans (measureReal_mono ?_)
  intro ω hω
  exact ramp_off ((sub_nonpos.mpr (show F ω ≤ m from hω)).trans (ramp_open hz hq))

def rampActive (G : Ω → ℝ) := {ω | G ω ≠ 0}

omit [IsProbabilityMeasure P] in
lemma active_null (hg : AEMeasurable G P) : NullMeasurableSet (rampActive G) P :=
  (hg.nullMeasurable (measurableSet_singleton 0)).compl

lemma active_half (hg : AEMeasurable G P) (hh : 1/2 ≤ P.real {ω | G ω = 0}) :
    P.real (rampActive G) ≤ 1/2 := by
  have hm : NullMeasurableSet {ω | G ω = 0} P := hg.nullMeasurable (measurableSet_singleton 0)
  change P.real {ω | G ω = 0}ᶜ ≤ 1/2
  rw [measureReal_compl₀ hm,probReal_univ]
  linarith

lemma active_bound (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → ℝ)
    (b : Bool) (m z q : ℝ) :
    P.real (rampActive (rampTail b m z q ∘ F)) ≤ sideMass P F b m ((1-1/q)*z) := by
  refine measureReal_mono ?_
  intro ω hω
  exact lt_of_not_ge fun he => hω (ramp_off he)

end Chord

end TetrominoDeposition.Cell
