/-
Le Chen. P:sh-chord A3, Chapter 20. The space of complete marked records and the measurable
operations at a cut. Adapted from Cell/ClockFilm, FilmOperations, FilmJoin and FilmMeas.
-/
module

public import TetrominoDeposition.Sh.RangesTarget
public import TetrominoDeposition.Cell.FilmOperations

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (prependRecord)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Only the clocks require a sample path restriction. All shapes and both
orientations are kept in the complete mark sequence at each anchor. -/
def filmSpace : Set Catalogue :=
  {f | ∀ i, f.1 i 0 = 0 ∧ Monotone (f.1 i) ∧ IsCadlag (f.1 i)}

abbrev Film := ↥filmSpace

def frames (f : Film) : Counts := f.val.1
def labels (f : Film) : Marks := f.val.2
abbrev tape (f : Film) := f.val

lemma tape_meas : Measurable tape := measurable_subtypeVal

lemma frames_meas : Measurable frames := tape_meas.fst

lemma labels_meas : Measurable labels := tape_meas.snd

lemma tape_eq (f : Film) : tape f = (frames f,labels f) := rfl

lemma record_tape : recordOf frames labels = tape := rfl

lemma film_set {E : Set Film} (he : MeasurableSet E) :
    ∃ D : Set Catalogue, MeasurableSet D ∧ tape ⁻¹' D = E :=
  MeasurableSpace.measurableSet_comap.mp he

lemma tape_inj {μ ρ : Measure Film} (he : μ.map tape = ρ.map tape) : μ = ρ := by
  ext E hE
  obtain ⟨D,hD,rfl⟩ := film_set hE
  rw [← Measure.map_apply tape_meas hD,he,Measure.map_apply tape_meas hD]

def early (t : Time) (f : Film) : Film := by
  refine ⟨atCut t (tape f),?_⟩
  intro i
  obtain ⟨hz,hm,hc⟩ := f.property i
  have hg : Monotone (fun u : Time => min u t) := fun _ _ h => min_le_min_right _ h
  refine ⟨?_,hm.comp hg,Cell.Chord.timed_sample hc hg (by fun_prop),fun u =>
    ⟨_,(hm.comp hg).tendsto_leftLim u⟩⟩
  simpa [atCut,tape,stopped] using hz

def late (t : Time) (f : Film) : Film := by
  refine ⟨resumeAt t (tape f),?_⟩
  intro i
  obtain ⟨_,hm,hc⟩ := f.property i
  have hg : Monotone (fun u : Time => t+u) := fun _ _ h => add_le_add_right h t
  have h : Monotone (fun u => f.val.1 i (t+u) - f.val.1 i t) :=
    fun _ _ he => Nat.sub_le_sub_right (hm (hg he)) _
  exact ⟨by simp [resumeAt,tape],h,
    (Cell.Chord.timed_sample hc hg (by fun_prop)).continuous_comp
      (continuous_of_discreteTopology (f:=fun k => k - f.val.1 i t)),
    fun u => ⟨_,h.tendsto_leftLim u⟩⟩

def roll (k : ℤ) (f : Film) : Film :=
  ⟨(shift (-k) f.val.1,shiftMarks (-k) f.val.2),
    fun i => f.property (i+ -k)⟩

def attachFilm (t : Time) (f g : Film) : Film := by
  refine ⟨prependRecord t (tape f) (tape g),?_⟩
  intro i
  obtain ⟨hz,hm,hc⟩ := f.property i
  obtain ⟨hz',hm',hc'⟩ := g.property i
  have hp : Monotone (fun u : Time => min u t) := fun _ _ h => min_le_min_right _ h
  have hq : Monotone (fun u : Time => u-t) := fun _ _ h => tsub_le_tsub_right h t
  have h : Monotone (fun u => f.val.1 i (min u t)+g.val.1 i (u-t)) :=
    fun _ _ h => Nat.add_le_add (hm (hp h)) (hm' (hq h))
  exact ⟨by simp [prependRecord,tape,hz,hz'],h,
    fun u => (Cell.Chord.timed_sample hc hp (by fun_prop) u).add (Cell.Chord.timed_sample hc' hq (by fun_prop) u),
    fun u => ⟨_,h.tendsto_leftLim u⟩⟩

lemma early_meas (t : Time) : Measurable (early t) :=
  ((atCut_meas t).comp tape_meas).subtype_mk

lemma late_meas (t : Time) : Measurable (late t) :=
  ((resume_meas t).comp tape_meas).subtype_mk

lemma roll_meas (k : ℤ) : Measurable (roll k) := by
  have hm : Measurable (shift (-k) : Counts → Counts) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hb : Measurable (shiftMarks (-k)) := Measurable.of_eval fun _ => measurable_pi_apply _
  exact ((hm.comp tape_meas.fst).prodMk (hb.comp tape_meas.snd)).subtype_mk

def stitch (t : Time) (p : Film × Film) := attachFilm t p.1 p.2
def separate (t : Time) (f : Film) := (early t f, late t f)

lemma separate_meas (t : Time) : Measurable (separate t) :=
  (early_meas t).prodMk (late_meas t)

lemma stitch_meas (t : Time) : Measurable (stitch t) := by
  have a : Measurable (fun p : Film × Film => tape p.1) := tape_meas.comp measurable_fst
  have b : Measurable (fun p : Film × Film => tape p.2) := tape_meas.comp measurable_snd
  suffices h : Measurable (fun p : Film × Film => prependRecord t (tape p.1) (tape p.2)) from
    h.subtype_mk
  refine (Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (a.fst.eval.eval.add b.fst.eval.eval)).prodMk (Measurable.of_eval fun p => ?_)
  have e : Measurable (fun z : Marks × ℕ => z.1 (p.1,p.2-z.2)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (p.1,p.2-k)
  have m : Measurable (fun z : Film × Film => (tape z.1).1 p.1 t) := a.fst.eval.eval
  exact Measurable.ite (measurableSet_lt measurable_const m) a.snd.eval
    (e.comp (b.snd.prodMk m))

lemma attach_meas {f g : Ω → Film} (t : Time) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => attachFilm t (f ω) (g ω)) :=
  (stitch_meas t).comp (hf.prodMk hg)

end TetrominoDeposition.Sh.Link.MarkReplace
