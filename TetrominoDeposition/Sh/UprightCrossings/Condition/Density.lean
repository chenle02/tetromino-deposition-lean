/-
Le Chen. T:sh-order, I13e–g. The guard is almost surely inactive under the upright law.
Book, Chapter 20. Adapts Sh.AnchorCrossings.Condition.Density.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Condition.Guard

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Graphical Shells Shells.Insertion Shells.Lines
open Cell (AxisZ Tag)
open Shells.Diameter (Region)
open Shells.Common (plant blank blank_regular blank_quiet plant_spec point_added QuietEnds)

namespace BoxLaw

variable {u : ℝ} {b : Band} {A : Set AxisZ} {read : Reader} {k : Request → Rule}

/-- Each new entry occurs among the launches of the output. The true mark
test for the output box therefore suffices for the draw. -/
lemma guard_of_output (hr : Extraction read) (hb : 0 < b.span)
    {X : Clock} {x : Seed}
    (ha : Applies read k (asks u b A) (atBox u) {()} X.1 x)
    (hw : onlyTrue (read b (u,0) (act read k (asks u b A) (atBox u) X (x,{()})).1)) :
    goodDraw read k u b A X x := by
  rw [ha.act] at hw
  obtain ⟨hy,hi,hL⟩ := ha.adds X.2
  let d := draw read k (asks u b A) (atBox u) X.1 x ()
  intro i h
  have hd : Added (u,0) d (u+(d.2 i).1) (d.2 i).2 := point_added.mpr ⟨i,h,rfl,rfl⟩
  have hs : Inside b (u,0) (u+(d.2 i).1) (d.2 i).2.1 :=
    (hi () (Finset.mem_singleton_self _) _ _ hd).2
  have hl := (hL _ _).mpr (.inr ⟨(),Finset.mem_singleton_self _,hd⟩)
  exact onlyTrue.added hw ((Split.added_read hr hb hy _ _ _).mpr ⟨hs,hl⟩)

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ]

lemma one_clock (hr : Extraction read) (hb : 0 < b.span)
    (hl : (box u b).Local (fun X => X ∈ A)) (hm : MeasurableSet A)
    (hw : ∀ᵐ X ∂μ, onlyTrue (read b (u,0) X))
    (he : mass μ read (request u b A) = μ A)
    (hp : MeasurePreserving f P μ)
    (hf : FiniteChanges.{v} P f μ read k (asks u b A))
    (θ : Measure Clock) (hθ : θ.map Subtype.val = μ) :
    (θ.prod (uniforms Unit)).map (uncurry (applyBox read k u b A)) ≤ (μ A)⁻¹ • θ ∧
    ∀ᵐ w ∂θ.prod (uniforms Unit), Adds (addSet read k u b A w.1 w.2) w.1
      (applyBox read k u b A w.1 w.2) ∧ (applyBox read k u b A w.1 w.2).1 ∈ A := by
  let r := asks u b A
  let o := atBox u
  let F := fun w : Clock × Seed => act read k r o w.1 (w.2,{()})
  have hd : (θ.prod (uniforms Unit)).map F ≤ (μ A)⁻¹ • θ := by
    have h := act_at_density hf hp hθ (alone r o ())
    rw [Finset.prod_singleton,show mass μ read (r ()) = μ A from he] at h
    exact h
  have hac : (θ.prod (uniforms Unit)).map F ≪ θ :=
    (Measure.absolutelyContinuous_of_le hd).trans Measure.smul_absolutelyContinuous
  have hw' : ∀ᵐ X ∂θ, onlyTrue (read b (u,0) X.1) := by
    rw [← hθ] at hw
    exact ae_of_ae_map measurable_subtypeVal.aemeasurable hw
  have hOut : ∀ᵐ w ∂θ.prod (uniforms Unit), onlyTrue (read b (u,0) (F w).1) :=
    ae_of_ae_map (act_at_meas hf.1 o {()}).aemeasurable (hac.ae_le hw')
  have ha := applies_ae hf hp hθ (alone r o ())
  have hg : ∀ᵐ w ∂θ.prod (uniforms Unit), goodDraw read k u b A w.1 w.2 :=
    (ha.and hOut).mono fun _ h => guard_of_output hr hb h.1 h.2
  have hs := act_success (o := o) hf hp hθ () hm fun _ hx hq =>
    (event_iff hr hb hl hx hq).mp
  constructor
  · have eq : uncurry (applyBox read k u b A) =ᵐ[θ.prod (uniforms Unit)] F :=
      hg.mono fun _ h => ite_eq_left h
    exact (Measure.map_congr eq).le.trans hd
  · filter_upwards [ha,hg,hs] with w h₁ h₂ h₃
    rw [addSet,applyBox,ite_eq_left h₂,ite_eq_left h₂]
    exact ⟨Applies.act_adds (fun _ _ _ h => inside_box (u := u) (b := b) h) h₁,h₃⟩

end BoxLaw

end TetrominoDeposition.Sh.Upright.Crossing
