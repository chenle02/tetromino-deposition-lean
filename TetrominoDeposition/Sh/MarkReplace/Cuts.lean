/-
Le Chen. P:sh-chord A3, Chapter 20. Cutting, joining and shifting keep the arrival indices of
all marks. Adapted from Cell/FilmCuts and FilmInverse.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Film

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (prependRecord)

lemma late_zero (f : Film) : late 0 f = f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i t
    simp [late,resumeAt,tape,(f.property i).1]
  funext p
  simp [late,resumeAt,tape,(f.property p.1).1]

lemma late_add (t s : Time) (f : Film) : late s (late t f) = late (t+s) f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    have h₁ := (f.property i).2.1 (le_self_add : t ≤ t+s)
    have h₂ := (f.property i).2.1 (le_self_add : t+s ≤ t+s+u)
    simp only [late,resumeAt,tape,← add_assoc]
    omega
  funext p
  have h := (f.property p.1).2.1 (le_self_add : t ≤ t+s)
  simp only [late,resumeAt,tape,← add_assoc,Nat.add_sub_of_le h]

lemma early_attach (t : Time) (f g : Film) : early t (attachFilm t f g) = early t f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    simp [early,atCut,stopped,attachFilm,prependRecord,tape,tsub_eq_zero_of_le
      (min_le_right u t),(g.property i).1]
  funext p
  simp only [early,atCut,stopped,attachFilm,prependRecord,tape,min_self,tsub_self,
    (g.property p.1).1,add_zero]
  by_cases h : p.2 < f.val.1 p.1 t <;> simp [h]

lemma late_attach (t : Time) (f g : Film) : late t (attachFilm t f g) = g := by
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    simp [late,attachFilm,prependRecord,resumeAt,tape,
      (g.property i).1]
  funext p
  simp [late,resumeAt,attachFilm,prependRecord,tape,(g.property p.1).1]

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
    rw [min_eq_right h,add_tsub_cancel_of_le h,Nat.add_sub_of_le ((f.property i).2.1 h)]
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

end TetrominoDeposition.Sh.Link.MarkReplace
