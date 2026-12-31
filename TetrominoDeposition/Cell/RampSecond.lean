/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampFirst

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

def secondCost (D R A Y W S π : ℝ) :=
  (A^2*Y)*(firstCost D*A*W*π)+48*R^(-(8000:ℝ))*S^2*π

lemma second_change (hs : Selection P F b m z q r S) (hg : IdentDistrib G F P P)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hd : D ≤ A) (hY : 0 < Y)
    (he : P.real {ω | D*A*Y < |F ω-G ω|} ≤ R^(-(11000:ℝ))*r^(-q))
    (hu : let Φ := rampTail b m z q
          (∫ ω, |Φ (F ω)-Φ (G ω)| ∂P) ≤ firstCost D*A*W*r^(-q)) :
    let Φ := rampTail b m z q
    (∫ ω, (Φ (F ω)-Φ (G ω))^2 ∂P) ≤ secondCost D R A Y W S (r^(-q)) := by
  have hh := hs.escaped hg hR (raised_cap hR hs.price hA hd hY he)
  have hp : 0 ≤ A^2*Y := by positivity
  exact (cap_first (hs.own.thin.square.sub (hs.rare hg).thin.square) hp).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu hp) hh.2.1)

end Chord

end TetrominoDeposition.Cell
