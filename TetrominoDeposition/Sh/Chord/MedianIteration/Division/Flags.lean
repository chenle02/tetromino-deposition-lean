/-
Le Chen. P:sh-chord A4c. A measurable parent flag unchanged on every child. Book, Chapters 14
and 20. Adapted from Cell/StripFlagNested, StripFlagReader, StripFlagClosure,
StripDivisionVersions.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Joint
public import TetrominoDeposition.Cell.ParentMean
public import TetrominoDeposition.Cell.StripVisitsIndex

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (parentFlag parentMass parentTest parent_flag_values pickHalf secondHit
  second_measurable pick_measurable SlideList recordScore undoSlides)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

open MarkReplace (refresh refresh_mp early late late_add early_attach refresh_late
  attachFilm attach_early)
open MarkReplace.Counting (refresh_refine)

namespace Parent

lemma erase_child (t s h l : Time) (hs : h+l ≤ s) (v : SlideList) (f g r : Film) :
    refresh t s (refreshChild (t+h) l v f g) r = refresh t s f r := by
  rw [refreshChild_eq]
  let y := windFilm (undoSlides v) g
  let x := refresh (t+h) l f y
  have hp : early t x = early t f := by
    unfold x
    erw [refresh_refine, early_attach]
  have hq : late (t+s) x = late (t+s) f := by
    obtain ⟨d,rfl⟩ := exists_add_of_le hs
    rw [← add_assoc t (h+l) d, ← add_assoc t h l, ← late_add (t+h+l) d x,
      ← late_add (t+h+l) d f]
    unfold x
    erw [refresh_late]
  change attachFilm t x (attachFilm s r (late (t+s) x)) =
    attachFilm t f (attachFilm s r (late (t+s) f))
  erw [hq, ← attach_early t x, hp, attach_early]

def flag (ρ : Measure Film) (t s : Time) (Y : Film → ℝ) (b : Bool) (m z q : ℝ) :=
  parentFlag ρ (fun p => Y (refresh t s p.1 p.2)) b m z q

lemma measurable (hc : Inputs μ ρ frames flags) (t s : Time)
    {Y : Film → ℝ} (hy : Measurable Y) (b : Bool) (m z q : ℝ) :
    Measurable (flag ρ t s Y b m z q) := by
  have := law_instance ρ
  have hm : Measurable (fun p : Film × Film => secondHit b m z q (Y (refresh t s p.1 p.2))) :=
    (second_measurable b m z q).comp (hy.comp (refresh_mp hc t s).measurable)
  exact pick_measurable.comp hm.stronglyMeasurable.integral_prod_right'.measurable

lemma agrees (hc : Inputs μ ρ frames flags) (t s : Time) (F : Catalogue → ℝ)
    {Y : Film → ℝ} (he : (F ∘ tape) =ᵐ[ρ] Y) (b : Bool) (m z q : ℝ) :
    flag ρ t s Y b m z q =ᵐ[ρ] parentTest ρ tape F b m z q t s ∘ tape := by
  have := law_instance ρ
  have hp : ∀ᵐ p : Film × Film ∂ρ.prod ρ, F (tape (refresh t s p.1 p.2)) =
      Y (refresh t s p.1 p.2) := (refresh_mp hc t s).quasiMeasurePreserving.ae he
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with f hf
  change pickHalf (∫ g, secondHit b m z q (Y (refresh t s f g)) ∂ρ) =
    pickHalf (∫ g, secondHit b m z q (F (tape (refresh t s f g))) ∂ρ)
  apply congrArg pickHalf
  exact integral_congr_ae (hf.mono fun g hg => congrArg (secondHit b m z q) hg.symm)

lemma unchanged (ρ : Measure Film) (t s h l : Time) (hs : h+l ≤ s)
    (Y : Film → ℝ) (b : Bool) (m z q : ℝ) (v : SlideList) (f g : Film) :
    flag ρ t s Y b m z q (refreshChild (t+h) l v f g) = flag ρ t s Y b m z q f := by
  simp only [flag, parentFlag, comp_apply, parentMass, erase_child t s h l hs]

end Parent

variable {s l : Time} {n : ℕ} {C π : ℝ}

lemma flags_for (hc : Inputs μ ρ frames flags) (T t : Time)
    (u : ℝ) (b : Bool) (m z q : ℝ) (hs : (n:Time)*l = s) (p : Fin n → SlideList) :
    let I := parentTest ρ tape (recordScore T u) b m z q t s ∘ tape
    (∫ f, I f ∂ρ) ≤ C*π →
    ∃ w : Film → ℝ, Measurable w ∧ (∀ f, w f = 0 ∨ w f = 1) ∧ w =ᵐ[ρ] I ∧
      ρ.real {f | w f = 1} ≤ C*π ∧
      ∀ (k : Fin n) f g, w (refreshChild (t+(k.val:Time)*l) l (p k) f g) = w f := by
  intro I hi
  have := law_instance ρ
  have hF : AEMeasurable (recordScore T u ∘ tape) ρ := MarkReplace.film_score_ae hc T u
  let Y := hF.mk _
  let w := Parent.flag ρ t s Y b m z q
  have hw : Measurable w := Parent.measurable hc t s hF.measurable_mk b m z q
  have hb : ∀ f, w f = 0 ∨ w f = 1 :=
    parent_flag_values ρ (fun p => Y (refresh t s p.1 p.2)) b m z q
  have he : w =ᵐ[ρ] I := Parent.agrees hc t s _ hF.ae_eq_mk b m z q
  have hx := fun h l hs => Parent.unchanged ρ t s h l hs Y b m z q
  refine ⟨w,hw,hb,he,?_,fun k => hx _ _ ((StripVisits.endpoint k l).trans_eq hs) (p k)⟩
  have h : {f | w f = 1}.indicator (fun _ => (1:ℝ)) = w := by
    funext f
    rcases hb f with h|h <;> simp [Set.indicator,h]
  have hm : MeasurableSet {f | w f = 1} := hw (measurableSet_singleton _)
  rw [← integral_congr_ae he] at hi
  have heq := integral_indicator (μ := ρ) (f := fun _ => (1:ℝ)) hm
  rw [h,setIntegral_const,smul_eq_mul,mul_one] at heq
  exact heq.ge.trans hi

end Marked

end TetrominoDeposition.Sh.Link
