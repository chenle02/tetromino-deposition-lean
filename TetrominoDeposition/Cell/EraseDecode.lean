/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LabelPart

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X A D V : List (Label L)} {p : ℤ → Bool} {J : GapTag}
  {y : ℤ} {u b : ℝ} {m : ℕ}

lemma outside_decode (X : List (Label L)) (d : ℤ) (p : ℤ → Bool) :
    (outsidePart (mask d p) X).map (decode d) =
      liftWord (rows (opposite p) (keepOrdinary (X.map (decode d)))) := by
  induction X with
  | nil => rfl
  | cons z X ih =>
    rcases z with ⟨i,e⟩
    by_cases h : i.val + 1 < L
    · cases he : p (d + i.cast) <;>
        simp [outsidePart,liftWord,rows,opposite,keepOrdinary,decode,mask,h,he] at ih ⊢ <;>
        exact ih
    · simp [outsidePart,liftWord,rows,keepOrdinary,decode,mask,h] at ih ⊢
      exact ih

lemma erased_decode (X : List (Label L)) (d : ℤ) (p : ℤ → Bool) :
    (eraseSite (lastLabel L) (withinPart (mask d p) X)).map (decode d) =
      liftWord (rows p (keepOrdinary (X.map (decode d)))) := by
  induction X with
  | nil => rfl
  | cons z X ih =>
    rcases z with ⟨i,e⟩
    by_cases h : i = lastLabel L
    · subst i
      simp [eraseSite,withinPart,liftWord,rows,keepOrdinary,decode,mask,is_ordinary] at ih ⊢
      exact ih
    · cases he : p (d+i.cast) <;>
        simp [eraseSite,withinPart,liftWord,rows,keepOrdinary,decode,mask,is_ordinary,h,he] at ih ⊢ <;>
        exact ih

end Competition

end TetrominoDeposition.Cell
