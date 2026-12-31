/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RareDifference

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

structure Selection (P : Measure Ω) (F : Ω → ℝ) (b : Bool)
    (m z q r S : ℝ) : Prop where
  source : TailSource P F m q r S
  order : 100 ≤ q
  pos : 0 < z
  large : 1 ≤ r
  scale : 0 < S
  band : sideMass P F b m ((1-1/q)*z) ≤ Real.exp 8*r^(-q)

variable {F' : Ω' → ℝ}

omit [IsProbabilityMeasure P] in
lemma Selection.price (hs : Selection P F b m z q r S) : 0 < r^(-q) :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le hs.large) _

omit [IsProbabilityMeasure P] in
lemma Selection.rare (hs : Selection P F b m z q r S) (he : IdentDistrib F' F Q P) :
    RareRamp Q (rampTail b m z q ∘ F') (r^(-q)) q S :=
  copy_ramp hs.source he hs.pos (by linarith [hs.order]) hs.band

lemma Selection.own (hs : Selection P F b m z q r S) :
    RareRamp P (rampTail b m z q ∘ F) (r^(-q)) q S :=
  hs.rare (IdentDistrib.refl hs.source.meas)

lemma Selection.escaped (hs : Selection P F b m z q r S)
    (he : IdentDistrib U F P P) (hR : 1 ≤ R)
    (hu : P.real {ω | Z < |F ω-U ω|} ≤ R^(-(10000:ℝ))*r^(-q)) :
    excessMoments P ((rampTail b m z q ∘ F)-(rampTail b m z q ∘ U))
      Z R (r^(-q)) 48 S := by
  refine difference_excess hs.own.thin (hs.rare he).thin hR hs.price hs.order
    hs.scale le_rfl (le_trans (measureReal_mono ?_) hu)
  intro ω hω
  exact lt_of_lt_of_le hω (ramp_short b m z q (F ω) (U ω))

end Chord

end TetrominoDeposition.Cell
