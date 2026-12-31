/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceGainTarget
public import TetrominoDeposition.Cell.CompetitionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
lemma align_box_step (d : ℤ) (L : ℕ) (g : Aligned p.original p.enlarged p.cut)
    (z : Launch) :
    let q := boxSend d L p z
    Aligned q.original q.enlarged q.cut := by
  rcases z with ⟨_|i,e⟩
  · exact g.more (boxAssign d L p.cut none) e
  · exact g.step i e

lemma align_box (d : ℤ) (L : ℕ) (g : Aligned p.original p.enlarged p.cut)
    (w : List Launch) :
    let q := w.foldl (boxSend d L) p
    Aligned q.original q.enlarged q.cut := by
  induction w generalizing p with
  | nil => exact g
  | cons z w ih => exact ih (align_box_step d L g z)

lemma original_word (d : ℤ) (L : ℕ) (p : Race) (w : List Launch) :
    (w.foldl (boxSend d L) p).original = applyPair p.original (keepOrdinary w) := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons,ih]
    rcases z with ⟨_|i,e⟩ <;> rfl

lemma enlarged_word (d : ℤ) (L : ℕ) (p : Race) (w : List Launch) :
    (w.foldl (boxSend d L) p).enlarged = applyPair p.enlarged (moved d L p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons,ih]
    rcases z with ⟨_|i,e⟩ <;> rfl

end Competition

end TetrominoDeposition.Cell
