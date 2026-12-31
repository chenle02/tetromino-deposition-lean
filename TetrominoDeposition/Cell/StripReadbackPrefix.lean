/-
Le Chen. Slides preserve the cut at the end of the child. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReadbackTarget
public import TetrominoDeposition.Cell.StripRefreshLaw
public import TetrominoDeposition.Cell.SubdivideSlide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReadback

variable {l : Time} {v : SlideList}

lemma slide_cut {t s : Time} (h : t+s ≤ l) (z : ℤ) (f g : Film) :
    slide t s z (attachFilm l f g) = attachFilm l (slide t s z f) g := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  have hs : slide t s z f =
      attachFilm (t+s) (attachFilm t f (roll z (late t f))) (late (t+s) f) := by
    rw [attach_chain, slide, turnEarly, late_add]
  rw [attach_refine (t+s) d f g, attach_refine t s f, slide_attach, hs,
    attach_chain (t+s) d, attach_chain t s]

lemma wind_cut (hv : endsBy v l) (f g : Film) :
    windFilm v (attachFilm l f g) = attachFilm l (windFilm v f) g := by
  induction v generalizing f with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨t,s,z⟩ := p
    have h : t+s ≤ l := hv (t,s,z) (by simp)
    rw [windFilm, slide_cut h, windFilm, ih (fun p hp => hv p (List.mem_cons_of_mem _ hp))]

lemma wind_prefix (hv : endsBy v l) {f g : Film} (h : early l f = early l g) :
    early l (windFilm v f) = early l (windFilm v g) := by
  have e : f = attachFilm l g (late l f) := by
    rw [← attach_early l g, ← h, attach_early, attach_late]
  conv_lhs => rw [e, wind_cut hv, early_attach]

lemma undo_ends (hv : endsBy v l) : endsBy (undoSlides v) l := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hv q (List.mem_reverse.mp hq)

/-- The new tape is recovered through l, including its right endpoint. -/
lemma restart_prefix (hv : endsBy v l) (a : Time) (f g : Film) :
    early l (windFilm v (late a (refreshChild a l v f g))) = early l g := by
  rw [refreshChild, refresh, late_attach, wind_cut hv, wind_undo, early_attach]

lemma splice_prefix (l : Time) (S : Set ℤ) (f g : Film) :
    early l (spliceRows S (f,g)) = spliceRows S (early l f, early l g) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i t
    by_cases hi : i ∈ S <;> simp [early, atCut, stopped, spliceRows, takeRows, tape, hi]
  funext p
  by_cases hp : p.1 ∈ S <;> simp [early, atCut, stopped, spliceRows, takeRows, tape, hp]

end StripReadback

end TetrominoDeposition.Cell
