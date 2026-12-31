/-
Le Chen. The cost of replacing just the visited strip. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripVisitsEvent
public import TetrominoDeposition.Cell.StripReplacementClosure
public import TetrominoDeposition.Cell.StripTruncationPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripVisits

def delta (T a l : Time) (v : SlideList) (u : ℝ) (b : Bool) (m z q : ℝ) (W : ℕ) (i : ℤ) :=
  StripTruncation.change (refreshChild a l v) (inStrip W i)ᶜ
    (StripReplacement.reader T u b m z q)

lemma excess {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {T a l : Time} {v : SlideList} {u : ℝ} {b : Bool} {m z q B R π C S : ℝ}
    (hc : MarkedClocks α ρ frames flags) (hv : endsBy v l) (ha : a+l ≤ T)
    (h : childChanges ρ α T a l u b m z q B R π C S) (W : ℕ) (i : ℤ) :
    excessMoments (ρ.prod (ρ.prod ρ)) (delta T a l v u b m z q W i) B R π C S :=
  ((stripReplacement α ρ hc T a l v hv ha u b m z q B R π C S h).1 (inStrip W i)ᶜ).2.2

end StripVisits

end TetrominoDeposition.Cell
