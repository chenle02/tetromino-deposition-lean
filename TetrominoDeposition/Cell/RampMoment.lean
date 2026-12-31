/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RareSquare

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

lemma chosen_moment (hs : TailSource P F m q r S)
    (hl : rampLevel P F B b m z q r A (Real.exp 8) S)
    (hr : 1 ≤ r) (hq : 8 ≤ q) (hC : 12*Real.exp 8 ≤ C) :
    rampMoment P (rampTail b m z q ∘ F) z q (r^(-q)) C S := by
  have hu := hl.2.2.2.2.2 1 (by constructor <;> norm_num)
  simp only [Nat.cast_one] at hu
  have hh := ramp_half hs.median b hl.1 hq
  have hg : RareRamp P (rampTail b m z q ∘ F) (r^(-q)) q S :=
    ⟨hs.ramp b hl.1 hq,(active_bound P F b m z q).trans hu⟩
  have hp := zero_lt_one.trans_le hr
  exact ⟨hg.thin.square,hh,ramp_floor hs.meas hl.1 hq hg.thin.square hh hl.2.1,
    hg.square (by positivity) hq hC⟩

end Chord

end TetrominoDeposition.Cell
