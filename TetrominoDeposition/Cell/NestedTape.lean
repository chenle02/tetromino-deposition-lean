/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StitchChain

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
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

lemma attach_refine (t s : Time) (f g : Film) :
    attachFilm (t+s) f g = attachFilm t f (attachFilm s (late t f) g) := by
  rw [← attach_chain,attach_late]

lemma renew_tape (t s : Time) (f g : Film) :
    tape (refresh t s f g) = renewPiece t s (tape f) (tape g) := rfl

lemma refresh_zero (t : Time) (f g : Film) : refresh t 0 f g = f := by
  rw [refresh,attach_origin,add_zero,attach_late]

lemma refresh_refine (t s d : Time) (f g : Film) :
    refresh (t+s) d f g = attachFilm t f (refresh s d (late t f) g) := by
  rw [refresh,attach_refine,refresh,late_add,add_assoc]

lemma refresh_splice (t s : Time) (f g v : Film) :
    refresh t s (attachFilm (t+s) f g) v = attachFilm t f (attachFilm s v g) := by
  rw [refresh,late_attach,attach_refine,← attach_early t (attachFilm t f _),
    early_attach,attach_early]

lemma refresh_overwrite (t s : Time) (f g v : Film) :
    refresh t s (refresh t s f g) v = refresh t s f v := by
  rw [refresh,refresh_late,← attach_early t (refresh _ _ _ _),
    refresh_early,attach_early]
  rfl

end Chord

end TetrominoDeposition.Cell
