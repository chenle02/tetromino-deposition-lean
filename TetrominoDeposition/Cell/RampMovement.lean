/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailPowers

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

lemma ramp_moves (b : Bool) (m z q : ℝ) (h : x ≤ y) :
    rampTail b m z q x ≤ rampTail b m z q y ∧
      rampTail b m z q y-rampTail b m z q x ≤ y-x := by
  cases b <;> simp only [rampTail,fromMedian,Bool.false_eq_true,↓reduceIte,max_def] <;>
    split_ifs <;> constructor <;> linarith

lemma ramp_short (b : Bool) (m z q x y : ℝ) :
    |rampTail b m z q x-rampTail b m z q y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · obtain ⟨h₁,h₂⟩ := ramp_moves b m z q h
    rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact h₂
  obtain ⟨h₁,h₂⟩ := ramp_moves b m z q h
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h)]
  exact h₂

lemma ramp_compare (b : Bool) (m z q : ℝ)
    (he : 0 ≤ e) (h : max x y ≤ w+e) :
    max (rampTail b m z q x) (rampTail b m z q y)-rampTail b m z q w ≤ e := by
  rw [sub_le_iff_le_add]
  have hh (u : ℝ) (hu : u ≤ w+e) : rampTail b m z q u ≤ e+rampTail b m z q w :=
    (ramp_moves b m z q hu).1.trans (by
      linarith only [(ramp_moves b m z q (le_add_of_nonneg_right (a:=w) he)).2])
  exact max_le (hh x ((le_max_left _ _).trans h)) (hh y ((le_max_right _ _).trans h))

lemma ramp_meas (b : Bool) (m z q : ℝ) : Measurable (rampTail b m z q) := by
  cases b <;> unfold rampTail fromMedian <;> simp <;> fun_prop

end Chord

end TetrominoDeposition.Cell
