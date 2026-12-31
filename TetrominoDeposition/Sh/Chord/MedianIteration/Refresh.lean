/-
Le Chen. P:sh-chord A4b. Replacing the marked child and entire rows. Book, Chapters 14 and 20.
Adapted from Cell/FilmWinds, UndoWinds, SiteRows, WholeRow, StripFilmLaw, StripRefreshLaw and
StripRampMoment.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.VisitsTarget
public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Slides
public import TetrominoDeposition.Sh.MarkReplace.Speed
public import TetrominoDeposition.Cell.StripFilmLaw
public import TetrominoDeposition.Cell.StripRampMoment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList windSlides undoSlides undo_cons takeRows wholeRow whole_meas
  select_meas select_mp carry_independence prepend_record_meas winds_meas rampTail ramp_meas ramp_short recordScore)

namespace Marked

lemma law_instance (ρ : Measure Film) [h : IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (show Measure MarkReplace.Film from ρ) := h

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma tape_meas : Measurable tape := measurable_subtypeVal

lemma spliceRows_tape (S : Set ℤ) (p : Film × Film) :
    tape (spliceRows S p) = takeRows S (tape p.1) (tape p.2) := by
  have hh : takeRows S (tape p.1) (tape p.2) ∈ filmSpace := by
    intro i
    by_cases h : i ∈ S
    · simpa only [takeRows, ite_eq_left h] using p.1.property i
    · simpa only [takeRows, ite_eq_right h] using p.2.property i
  rw [spliceRows, asFilm, dite_eq_left hh]

lemma spliceRows_meas (S : Set ℤ) : Measurable (spliceRows S) := by
  have hm : Measurable (fun p : Film × Film => takeRows S (tape p.1) (tape p.2)) :=
    (select_meas S).comp ((tape_meas.comp measurable_fst).prodMk
      (tape_meas.comp measurable_snd))
  have he : Measurable (fun p => tape (spliceRows S p)) := by
    simp only [spliceRows_tape]
    exact hm
  exact he.subtype_mk

lemma film_rows_indep (hc : Inputs μ ρ frames flags) :
    iIndepFun wholeRow (ρ.map tape) := by
  let J : Marks → ℤ → ℕ → Mark := fun g a k => g (a,k)
  have hJ : Measurable J :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have hi : iIndepFun (fun i f => J (flags f) i) ρ := by
    refine regroup hc.2.1 hc.2.2.2.1 (K := fun _ : ℤ => ℕ) Prod.mk ?_
    rintro ⟨i,k⟩ ⟨j,l⟩ (he : (i,k) = (j,l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  have hm : IsProbabilityMeasure (ρ.map tape) :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hd : IdentDistrib tape id ρ (ρ.map tape) :=
    ⟨tape_meas.aemeasurable,measurable_id.aemeasurable,Measure.map_id.symm⟩
  refine carry_independence tape_meas measurable_id hd wholeRow whole_meas ?_
  exact join_rows hc.1.1 (hJ.comp hc.2.1) hc.1.2.2.1 hi
    (hc.2.2.1.comp measurable_id hJ)

lemma splice_mp (hc : Inputs μ ρ frames flags) (S : Set ℤ) :
    MeasurePreserving (spliceRows S) (ρ.prod ρ) ρ := by
  have hm : IsProbabilityMeasure (ρ.map tape) :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas, rfl⟩
  refine ⟨spliceRows_meas S, MarkReplace.tape_inj ?_⟩
  change Measure.map tape _ = _
  rw [Measure.map_map tape_meas (spliceRows_meas S)]
  rw [show tape ∘ spliceRows S = fun p : Film × Film =>
    takeRows S (tape p.1) (tape p.2) from funext (spliceRows_tape S)]
  exact ((select_mp (film_rows_indep hc) S).comp (ht.prod ht)).map_eq

open MarkReplace (slide slide_eq slide_mp refresh refresh_mp late)
open MarkReplace.Counting (slide_inverse)

def windFilm : SlideList → Film → Film
  | [], f => f
  | (t,s,z)::v, f => windFilm v (slide t s z f)

lemma tape_wind (v : SlideList) (f : Film) :
    tape (windFilm v f) = windSlides v (tape f) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [windFilm, windSlides, ih (slide t s z f)]
    exact congrArg (windSlides v) (slide_eq t s z f)

lemma winds_mp (hc : Inputs μ ρ frames flags) (v : SlideList) :
    MeasurePreserving (windFilm v) ρ ρ := by
  have := law_instance ρ
  induction v with
  | nil => exact MeasurePreserving.id _
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    exact ih.comp (slide_mp hc t s z)

lemma winds_append (v u : SlideList) (f : Film) :
    windFilm (v ++ u) f = windFilm u (windFilm v f) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    exact ih (slide t s z f)

lemma undo_wind (v : SlideList) (f : Film) :
    windFilm (undoSlides v) (windFilm v f) = f := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [undo_cons,winds_append]
    change slide t s (-z) (windFilm (undoSlides v) (windFilm v (slide t s z f))) = f
    rw [ih (slide t s z f)]
    exact slide_inverse t s z f

lemma wind_undo (v : SlideList) (f : Film) :
    windFilm v (windFilm (undoSlides v) f) = f := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [undo_cons,winds_append]
    change windFilm v (slide t s z (slide t s (-z) (windFilm (undoSlides v) f))) = f
    have h := slide_inverse t s (-z) (windFilm (undoSlides v) f)
    rw [neg_neg] at h
    rw [h,ih]

lemma refreshChild_eq (a l : Time) (v : SlideList) (f g : Film) :
    refreshChild a l v f g = refresh a l f (windFilm (undoSlides v) g) := by
  have e : readChild a l v f (tape g) = tape (refresh a l f (windFilm (undoSlides v) g)) := by
    rw [readChild, ← tape_wind]
    rfl
  have h : tape (refresh a l f (windFilm (undoSlides v) g)) ∈ filmSpace :=
    (refresh a l f (windFilm (undoSlides v) g)).property
  rw [refreshChild, e, asFilm, dite_eq_left h]
  rfl

lemma refreshChild_tape (a l : Time) (v : SlideList) (f g : Film) :
    tape (refreshChild a l v f g) = readChild a l v f (tape g) := by
  rw [refreshChild_eq, readChild, ← tape_wind]
  rfl

lemma refreshChild_mp (hc : Inputs μ ρ frames flags) (a l : Time) (v : SlideList) :
    MeasurePreserving (uncurry (refreshChild a l v)) (ρ.prod ρ) ρ := by
  have := law_instance ρ
  rw [show refreshChild a l v = fun f g => refresh a l f (windFilm (undoSlides v) g)
    from funext fun f => funext (refreshChild_eq a l v f)]
  exact (refresh_mp hc a l).comp ((MeasurePreserving.id ρ).prod (winds_mp hc (undoSlides v)))

lemma readChild_joint (a l : Time) (v : SlideList) :
    Measurable (uncurry (readChild a l v)) := by
  have hx : Measurable (fun p : Film × Catalogue => tape p.1) :=
    tape_meas.comp measurable_fst
  exact prepend_record_meas a hx (prepend_record_meas l
    ((winds_meas (undoSlides v)).comp measurable_snd) ((resume_meas (a+l)).comp hx))

lemma readChild_meas (a l : Time) (v : SlideList) (f : Film) :
    Measurable (readChild a l v f) :=
  (readChild_joint a l v).comp (show Measurable (fun x : Catalogue => (f,x)) from
    measurable_prodMk_left)

lemma rampReader_meas (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) :
    Measurable (rampReader T u b m z q) := by
  have hp : Measurable (fun a : ScoreField => (a 0 (initialWindow T) .output u).1) :=
    measurable_id.eval.eval.eval.eval.fst
  exact (ramp_meas b m z q).comp (hp.comp (scores_meas.comp tape_meas))

lemma rampReader_eq (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) (f : Film)
    (hf : MarkReplace.readyFilm f) :
    rampReader T u b m z q f = rampTail b m z q (recordScore T u (tape f)) := by
  rw [rampReader, show tape f = (MarkReplace.frames f, flags f) from rfl, scores_eq hf.1 hf.2]
  rfl

lemma rampReader_two (hc : Inputs μ ρ frames flags)
    (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) :
    MemLp (rampReader T u b m z q) 2 ρ := by
  let X := scoreFromZero frames flags .output u 0 T
  have he : integrableExpSet X ρ = univ :=
    eq_univ_of_forall (score_exp_int hc .output u 0 T)
  have hx : MemLp X 2 ρ := by
    simpa using memLp_of_mem_interior_integrableExpSet
      (show (0 : ℝ) ∈ interior (integrableExpSet X ρ) by simp [he]) (2 : ℝ≥0)
  have hm := rampReader_meas T u b m z q
  refine (hx.abs.add (memLp_const |rampTail b m z q 0|)).mono' hm.aestronglyMeasurable ?_
  have := law_instance ρ
  filter_upwards [MarkReplace.film_ready hc] with f hf
  rw [Real.norm_eq_abs, rampReader_eq T u b m z q _ hf]
  change |rampTail b m z q (X f)| ≤ |X f| + |rampTail b m z q 0|
  have h := ramp_short b m z q (X f) 0
  rw [sub_zero] at h
  have ht := abs_add_le (rampTail b m z q (X f) - rampTail b m z q 0) (rampTail b m z q 0)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add h le_rfl)

end Marked

end TetrominoDeposition.Sh.Link
