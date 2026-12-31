/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.UndoWinds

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma roll_prepend (t : Time) (z : ℤ) (f g : Film) :
    roll z (attachFilm t f g) = attachFilm t (roll z f) (roll z g) := by
  apply Subtype.ext
  rfl

lemma slide_roll (t s : Time) (z q : ℤ) (f : Film) :
    slide t s z (roll q f) = roll q (slide t s z f) := by
  simp only [slide,turnEarly,roll_late,roll_prepend,roll_sum,add_comm z q]

lemma wind_roll (v : SlideList) (z : ℤ) (f : Film) :
    windFilm v (roll z f) = roll z (windFilm v f) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,q⟩ := a
    rw [windFilm,slide_roll,ih,windFilm]

lemma wind_move (v : SlideList) (z : ℤ) (f : Film) :
    windSlides v (moveRows z (tape f)) = moveRows z (windSlides v (tape f)) := by
  change windSlides v (tape (roll z f)) = _
  rw [← tape_wind,← tape_wind,wind_roll]
  rfl

end Chord

end TetrominoDeposition.Cell
