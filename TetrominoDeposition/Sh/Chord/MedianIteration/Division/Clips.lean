/-
Le Chen. P:sh-chord A4c. Centred clipped readers and spatial averages. Book, Chapters 14 and
20. Adapted from Cell/StripClipVersion, StripClipMean, WindCommute, StripClipSlide,
StripDivisionRead and StripDivisionVersions.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Readback
public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.ClipChange
public import TetrominoDeposition.Cell.StripVisitsIndex
public import TetrominoDeposition.Cell.SlideBound
public import TetrominoDeposition.Cell.StripAverageLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (clippedChild clip_uniform ramp_pull SlideList undoSlides StripInvariant
  row_mem stripAverage_integral stripAverage moveRows averageSlide endsBy)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

open MarkReplace (refresh refresh_mp roll late late_add slide slide_mp slide_eq turnEarly
  attachFilm roll_early)
open MarkReplace.Counting (pieceAvg centeredChild RecordModel proj_ae projectPiece centered_zero
  roll_late roll_sum)

namespace Clip

lemma reader (F : Film → ℝ) (hm : Measurable F) :
    ∃ Z : Catalogue → ℝ, Measurable Z ∧ ∀ f, Z (tape f) = F f := by
  have h : Measurable[MeasurableSpace.comap tape inferInstance] F := hm
  obtain ⟨G,hG,e⟩ := h.exists_eq_measurable_comp
  exact ⟨G,hG,fun f => congrFun e.symm f⟩

lemma version (hc : Inputs μ ρ frames flags) (t s h l : Time)
    (hs : h+l ≤ s) (B : ℝ) (Φ : Catalogue → ℝ) (hB : 0 ≤ B)
    (hΦ : MemLp (Φ ∘ tape) 2 ρ) :
    let C := clippedChild ρ tape Φ t s h l B
    ∃ Z : Catalogue → ℝ, Measurable Z ∧
      (∀ᵐ f ∂ρ, Z (tape f) = C (tape f) ∧
        |Z (tape f)| ≤ 2*B) ∧
      pieceAvg ρ (t+h) l (fun f => Z (tape f)) =ᵐ[ρ] 0 := by
  obtain ⟨d,rfl⟩ := exists_add_of_le hs
  intro C
  have := law_instance ρ
  let X := hΦ.toLp _
  have hp : RecordModel ρ ρ id tape Φ X :=
    ⟨MeasurePreserving.id _, Eventually.of_forall fun _ => rfl, hΦ.coeFn_toLp⟩
  let Y : Lp ℝ 2 ρ := centeredChild hc t h l d B X
  have he : ⇑Y =ᵐ[ρ] C ∘ tape := (hp.center hc t h l d B).value
  obtain ⟨Z,hz,hZ⟩ := reader Y (Lp.stronglyMeasurable Y).measurable
  refine ⟨Z,hz,?_,?_⟩
  · filter_upwards [he] with f hf
    rw [hZ, hf, comp_apply]
    exact ⟨rfl, clip_uniform ρ tape Φ t (h+l+d) h l hB (tape f)⟩
  erw [show (fun f => Z (tape f)) = ⇑Y from funext hZ]
  have hy := proj_ae hc (t+h) l Y
  rw [show projectPiece hc (t+h) l Y = 0 from centered_zero hc t h l d B X] at hy
  exact hy.symm.trans (Lp.coeFn_zero ℝ 2 ρ)

variable {Z : Catalogue → ℝ} {B : ℝ}

lemma fresh_mean (hc : Inputs μ ρ frames flags) (a l : Time) (v : SlideList)
    (hz : Measurable Z) (f : Film) :
    (∫ x, Z (readChild a l v f x) ∂ρ.map tape) =
      pieceAvg ρ a l (fun e => Z (tape e)) f := by
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas, rfl⟩
  have hm : Measurable (fun x => Z (readChild a l v f x)) :=
    hz.comp (readChild_meas a l v f)
  let F := fun g => Z (tape (refresh a l f g))
  have := law_instance ρ
  have hf : Measurable F :=
    (hz.comp tape_meas).comp
      ((refresh_mp hc a l).measurable.comp measurable_prodMk_left)
  refine (ramp_pull ht hm.aemeasurable).integral_eq.symm.trans ?_
  refine Eq.trans ?_ (ramp_pull (winds_mp hc (undoSlides v)) hf.aemeasurable).integral_eq
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  rw [comp_apply, ← refreshChild_tape, refreshChild_eq]
  rfl

lemma centered (hc : Inputs μ ρ frames flags) (a l : Time) (v : SlideList)
    (W L : ℕ) (hz : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B)
    (h0 : pieceAvg ρ a l (fun f => Z (tape f)) =ᵐ[ρ] 0) :
    let μ := ρ.map tape
    let U := fun f => Z ∘ readChild a l v f
    ∀ᵐ f ∂ρ, (∫ x, U f x ∂μ) = 0 ∧ (∫ x, stripAverage W L (U f) x ∂μ) = 0 := by
  intro μ U
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hs : StripInvariant μ W := strips_invariant hc W
  filter_upwards [h0, section_bound hc a l v hz hb] with f hf h
  have hm : Measurable (U f) := hz.comp (readChild_meas a l v f)
  have hi := (row_mem (X := U f) hm h).integrable one_le_two
  have he : (∫ x, U f x ∂μ) = 0 := (fresh_mean hc a l v hz f).trans hf
  exact ⟨he, (stripAverage_integral hs L hi).trans he⟩

lemma roll_prepend (t : Time) (z : ℤ) (f g : MarkReplace.Film) :
    roll z (attachFilm t f g) = attachFilm t (roll z f) (roll z g) := by
  apply Subtype.ext
  rfl

lemma slide_roll (t s : Time) (z q : ℤ) (f : MarkReplace.Film) :
    slide t s z (roll q f) = roll q (slide t s z f) := by
  simp only [slide,turnEarly,roll_late,roll_prepend,roll_sum,add_comm z q]

lemma wind_roll (v : SlideList) (z : ℤ) (f : Film) :
    windFilm v (roll z f) = roll z (windFilm v f) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,q⟩ := a
    erw [windFilm,slide_roll,ih,windFilm]

variable {C : Catalogue → ℝ}

lemma read_slide (a l : Time) (v : SlideList) (k : ℤ) (f : Film) :
    readChild a l v f (moveRows k (tape (windFilm v (late a f)))) =
      (tape (slide a l k f)) := by
  change readChild a l v f (tape (roll k (windFilm v (late a f)))) = _
  erw [← refreshChild_tape, refreshChild_eq, wind_roll, undo_wind, refresh, slide, turnEarly, late_add]

lemma average_eq (hc : Inputs μ ρ frames flags) (a l : Time) (v : SlideList)
    (W L : ℕ) (he : ∀ᵐ f ∂ρ, Z (tape f) = C (tape f)) :
    ∀ᵐ f ∂ρ, stripAverage W L (Z ∘ readChild a l v f) (tape (windFilm v (late a f))) =
      averageSlide C a l W L (tape f) := by
  have := law_instance ρ
  have hall : ∀ᵐ f ∂ρ, ∀ k : ℤ, Z (tape (slide a l k f)) =
      C (tape (slide a l k f)) :=
    ae_all_iff.mpr fun k => (slide_mp hc a l k).quasiMeasurePreserving.ae he
  filter_upwards [hall] with f hf
  unfold stripAverage averageSlide
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [comp_apply, read_slide, hf]
  exact congrArg C (slide_eq a l (-(j*(W:ℤ))) f)

/-- Here both averages use Z itself. This comparison needs no law. -/
lemma average_refresh (a l : Time) (v : SlideList) (hv : endsBy v l)
    (W L : ℕ) (Z : Catalogue → ℝ) (f g : Film) :
    let X := refreshChild a l v f g
    stripAverage W L (Z ∘ readChild a l v X) (tape (windFilm v (late a X))) =
      stripAverage W L (Z ∘ readChild a l v f) (tape g) := by
  intro X
  unfold stripAverage
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let k := -(j*(W:ℤ))
  change Z (readChild a l v X (tape (roll k (windFilm v (late a X))))) =
    Z (readChild a l v f (tape (roll k g)))
  apply congrArg Z
  apply overwrite hv
  erw [← roll_early, ← roll_early, restart_prefix hv]

end Clip

def Centered (ρ : Measure Film) (a l : Time) (p : SlideList) (W L : ℕ)
    (Z : Catalogue → ℝ) (U : Film → ℝ) : Prop :=
  let V := fun f => stripAverage W L (Z ∘ readChild a l p f)
  (∀ᵐ f ∂ρ, (∫ x, V f x ∂ρ.map tape) = 0) ∧
  (fun f => V f (tape (windFilm p (late a f)))) =ᵐ[ρ] U

variable {s l : Time} {n W : ℕ} {B C π : ℝ}

lemma version (hc : Inputs μ ρ frames flags) (t : Time) (hs : (n:Time)*l = s)
    (k : Fin n) (p : SlideList) (L : ℕ)
    (Φ : Catalogue → ℝ) (hb : 0 ≤ B) (hΦ : MemLp (Φ ∘ tape) 2 ρ) :
    let Y := clippedChild ρ tape Φ t s ((k.val:Time)*l) l B
    let a := t+(k.val:Time)*l
    (∫ f, (Y ∘ tape) f ^ 2 ∂ρ) ≤ C*π*B^2 →
    ∃ Z : Catalogue → ℝ, Measurable Z ∧
      (∀ᵐ f ∂ρ, Z (tape f) = Y (tape f) ∧ |Z (tape f)| ≤ 2*B) ∧
      Centered ρ a l p W L Z (averageSlide Y a l W L ∘ tape) ∧
      (∫ f, Z (tape f) ^ 2 ∂ρ) ≤ C*π*B^2 := by
  intro Y a h
  obtain ⟨Z,hz,he,h0⟩ :=
    Clip.version hc t s _ l ((StripVisits.endpoint k l).trans_eq hs) B Φ hb hΦ
  have h₁ := Clip.centered hc a l p W L hz (he.mono fun _ h => h.2) h0
  have h₂ := Clip.average_eq hc a l p W L (C := Y) (he.mono fun _ h => h.1)
  refine ⟨Z,hz,he,⟨h₁.mono fun _ hf => hf.2,h₂⟩,le_trans (le_of_eq (integral_congr_ae ?_)) h⟩
  filter_upwards [he] with f hf
  exact congrArg (fun x : ℝ => x^2) hf.1

end Marked

end TetrominoDeposition.Sh.Link
