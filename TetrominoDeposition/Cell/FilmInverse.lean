/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

lemma attach_early (t : Time) (f g : Film) : attachFilm t (early t f) g = attachFilm t f g := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    simp [early,atCut,stopped,attachFilm,prependRecord,tape]
  funext p
  simp only [early,atCut,stopped,attachFilm,prependRecord,tape,min_self]
  by_cases h : p.2 < f.val.1 p.1 t <;> simp [h]

lemma attach_late (t : Time) (f : Film) : attachFilm t f (late t f) = f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    simp only [attachFilm,prependRecord,tape,late,resumeAt]
    rcases le_total u t with h|h
    · rw [min_eq_left h,tsub_eq_zero_of_le h,add_zero,tsub_self,add_zero]
    rw [min_eq_right h,add_tsub_cancel_of_le h,Nat.add_sub_of_le ((f.property.1 i).2.1 h)]
  funext p
  simp only [attachFilm,prependRecord,tape,late,resumeAt]
  split
  · rfl
  next h => rw [Nat.add_sub_of_le (le_of_not_gt h)]

lemma stitch_left (t : Time) : LeftInverse (stitch t) (separate t) := by
  intro f
  exact (attach_early t f (late t f)).trans (attach_late t f)

lemma early_early (t : Time) (f : Film) : early t (early t f) = early t f := by
  have h := congrArg (early t) (attach_early t f f)
  rwa [early_attach,early_attach] at h

lemma roll_early (t : Time) (k : ℤ) (f : Film) :
    roll k (early t f) = early t (roll k f) := by
  apply Subtype.ext
  rfl

end Chord

end TetrominoDeposition.Cell
