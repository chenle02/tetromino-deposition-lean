/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.CenteringCost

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
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma roll_late (s : Time) (z : ℤ) (f : Film) :
    late s (roll z f) = roll z (late s f) := by
  apply Subtype.ext
  rfl

lemma turn_attach (s : Time) (z : ℤ) (f g : Film) :
    turnEarly s z (attachFilm s f g) = attachFilm s (roll z f) g := by
  rw [turnEarly,late_attach,← attach_early s (roll _ _),← roll_early,
    early_attach,roll_early,attach_early]

lemma slide_attach (t s : Time) (z : ℤ) (f g v : Film) :
    slide t s z (attachFilm t f (attachFilm s g v)) =
      attachFilm t f (attachFilm s (roll z g) v) := by
  rw [slide,late_attach,turn_attach,← attach_early t (attachFilm _ _ _),
    early_attach,attach_early]

lemma slide_inverse (t s : Time) (z : ℤ) (f : Film) :
    slide t s (-z) (slide t s z f) = f := by
  rw [show slide t s z f = attachFilm t f
    (attachFilm s (roll z (late t f)) (late s (late t f))) from rfl,
    slide_attach,roll_sum,neg_add_cancel,roll_zero,attach_late,attach_late]

lemma slide_divide (t s d : Time) (z : ℤ) (f : Film) :
    slide t (s+d) z f = slide t s z (slide (t+s) d z f) := by
  have h : slide (t+s) d z f =
      attachFilm t f (attachFilm s (late t f) (turnEarly d z (late (t+s) f))) :=
    attach_refine _ _ _ _
  rw [h,slide_attach,slide,turnEarly,attach_refine,roll_late,late_add,
    ← late_add s d,late_add t s]
  rfl

end Chord

end TetrominoDeposition.Cell
