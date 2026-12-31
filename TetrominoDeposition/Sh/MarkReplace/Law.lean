/-
Le Chen. P:sh-chord A3, Chapter 20. A deterministic cut gives independent past and future
records. A spatial shift of every marked anchor on the middle interval preserves the law.
Adapted from Cell/FilmLaw, FilmShift and FilmSlide.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Cuts
public import TetrominoDeposition.Cell.SpatialLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (slideRecord clipRecord)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def pastLaw (ρ : Measure Film) (t : Time) := ρ.map (early t)

lemma save_early (ρ : Measure Film) (t : Time) :
    MeasurePreserving (early t) ρ (pastLaw ρ t) := ⟨early_meas t,rfl⟩

instance past_probability (ρ : Measure Film) [IsProbabilityMeasure ρ] (t : Time) :
    IsProbabilityMeasure (pastLaw ρ t) := (Measure.isProbabilityMeasure_map_iff (early_meas t).aemeasurable).mpr inferInstance

lemma split_film (hc : Inputs μ ρ frames labels) (t : Time) :
    MeasurePreserving (separate t) ρ ((pastLaw ρ t).prod ρ) := by
  refine ⟨separate_meas t,?_⟩
  have h := cut_joint hc t
  dsimp only at h
  rw [record_tape] at h
  symm
  apply Measure.prod_eq
  intro U V hU hV
  obtain ⟨B,hB,rfl⟩ := film_set hU
  obtain ⟨D,hD,rfl⟩ := film_set hV
  rw [Measure.map_apply (separate_meas t) ((tape_meas hB).prod (tape_meas hD)),
    pastLaw,Measure.map_apply (early_meas t) (tape_meas hB)]
  have he := congrArg (fun ν : Measure (Catalogue × Catalogue) => ν (B ×ˢ D)) h
  rw [Measure.map_apply ((cutPair_meas t).comp tape_meas) (hB.prod hD),
    Measure.prod_prod,Measure.map_apply ((atCut_meas t).comp tape_meas) hB,
    Measure.map_apply tape_meas hD] at he
  exact he

lemma late_mp (hc : Inputs μ ρ frames labels) (t : Time) :
    MeasurePreserving (late t) ρ ρ :=
  measurePreserving_snd.comp (split_film hc t)

lemma stitch_mp (hc : Inputs μ ρ frames labels) (t : Time) :
    MeasurePreserving (stitch t) ((pastLaw ρ t).prod ρ) ρ :=
  mp_back (split_film hc t) (stitch_meas t) (stitch_left t)

lemma roll_mp (hc : Inputs μ ρ frames labels) (k : ℤ) :
    MeasurePreserving (roll k) ρ ρ := by
  refine ⟨roll_meas k,tape_inj ?_⟩
  rw [Measure.map_map tape_meas (roll_meas k)]
  have h := (catalogue_input_shift hc (-k)).map_eq
  exact h

lemma roll_past (hc : Inputs μ ρ frames labels) (t : Time) (k : ℤ) :
    MeasurePreserving (roll k) (pastLaw ρ t) (pastLaw ρ t) := by
  apply mp_of_first (save_early ρ t) (roll_meas k)
  rw [show roll k ∘ early t = early t ∘ roll k from funext (roll_early t k)]
  exact (save_early ρ t).comp (roll_mp hc k)

lemma attach_mp (hc : Inputs μ ρ frames labels) (t : Time) :
    MeasurePreserving (stitch t) (ρ.prod ρ) ρ := by
  have h := (stitch_mp hc t).comp ((save_early ρ t).prod (MeasurePreserving.id ρ))
  have he : stitch t ∘ Prod.map (early t) id = stitch t :=
    funext fun p => attach_early t p.1 p.2
  rwa [he] at h

def turnEarly (t : Time) (k : ℤ) (f : Film) := attachFilm t (roll k f) (late t f)

lemma turn_mp (hc : Inputs μ ρ frames labels) (s : Time) (k : ℤ) :
    MeasurePreserving (turnEarly s k) ρ ρ := by
  have h := (stitch_mp hc s).comp (((roll_past hc s k).prod
    (MeasurePreserving.id ρ)).comp (split_film hc s))
  have he : stitch s ∘ (Prod.map (roll k) id ∘ separate s) = turnEarly s k := by
    funext f
    change attachFilm s (roll k (early s f)) (late s f) = _
    rw [roll_early,attach_early]
    rfl
  rwa [he] at h

def slide (t s : Time) (k : ℤ) (f : Film) :=
  attachFilm t f (turnEarly s k (late t f))

lemma slide_mp (hc : Inputs μ ρ frames labels) (t s : Time) (k : ℤ) :
    MeasurePreserving (slide t s k) ρ ρ := by
  have h := (stitch_mp hc t).comp (((MeasurePreserving.id _).prod
    (turn_mp hc s k)).comp (split_film hc t))
  have he : stitch t ∘ (Prod.map id (turnEarly s k) ∘ separate t) = slide t s k :=
    funext fun f => attach_early t f _
  rwa [he] at h

lemma slide_eq (t s : Time) (k : ℤ) (f : Film) :
    tape (slide t s k f) = slideRecord t s k (tape f) := by
  rw [slide,turnEarly,late_add]
  rfl

def excerpt (t s : Time) (f : Film) := early s (late t f)

lemma excerpt_eq (t s : Time) (f : Film) :
    tape (excerpt t s f) = clipRecord t s (tape f) := rfl

lemma slide_early (t s : Time) (k : ℤ) (f : Film) :
    early t (slide t s k f) = early t f := early_attach t f _

lemma slide_middle (t s : Time) (k : ℤ) (f : Film) :
    excerpt t s (slide t s k f) = roll k (excerpt t s f) := by
  rw [excerpt,slide,late_attach,turnEarly,early_attach,excerpt,roll_early]

lemma slide_late (t s : Time) (k : ℤ) (f : Film) :
    late (t+s) (slide t s k f) = late (t+s) f := by
  rw [← late_add,slide,late_attach,turnEarly,late_attach,late_add]

end TetrominoDeposition.Sh.Link.MarkReplace
