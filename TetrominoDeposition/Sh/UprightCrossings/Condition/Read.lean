/-
Le Chen. T:sh-order, I13e–g. Reading an event and its mass at the two quiet faces. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Condition.Read.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Condition.Increasing
public import TetrominoDeposition.Shells.Lines.SingleAct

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

variable {u : ℝ} {b : Band} {A : Set AxisZ} {read : Reader} {X : AxisZ}

lemma inside_box {t : ℝ} {i : ℤ} (h : Inside b (u,0) t i) :
    t ∈ Ioo (box u b).lo (box u b).hi ∧ i ∈ (box u b).sites :=
  ⟨h.1,show i ∈ b.sites from by simpa using h.2⟩

lemma code_meas (hr : Extraction read) (hb : 0 < b.span) :
    Measurable (read b (u,0)) :=
  (hr b hb).1.comp (measurable_const.prodMk measurable_id)

lemma event_meas (hm : MeasurableSet A) :
    MeasurableSet (request u b A).event :=
  hm.preimage ((Common.plant_meas u).comp (measurable_id.prodMk measurable_const))

/-- Time zero is absent on both halves. A boundary point cannot affect this
identification since the two faces are quiet. -/
lemma event_iff (hr : Extraction read) (hb : 0 < b.span)
    (hl : (box u b).Local (fun X => X ∈ A)) (hx : RegularAxis X) (hq : QuietEnds u b.span X) :
    X ∈ SuccessAt read (request u b A) (u,0) ↔ X ∈ A := by
  obtain ⟨hc,ht⟩ := plant_spec (u := u) blank_regular
    ((hr b hb).2 (u,0) X hx).1 (fun _ _ _ => blank_quiet _)
  change plant u (read b (u,0) X) blank ∈ A ↔ X ∈ A
  refine Iff.of_eq (hl _ _ hc hx fun t h z hz => ?_)
  rw [ht,or_iff_right (blank_quiet t z),Split.added_read hr hb hx]
  refine ⟨fun H => H.2.2,fun H => ⟨fun h₀ => Selected.zero_quiet X z (h₀ ▸ H),?_,H⟩⟩
  exact ⟨Common.inside_open hq h H,by simpa using (show z.1 ∈ b.sites from hz)⟩

lemma event_mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    {μ : Measure AxisZ} (hf : MeasurePreserving f P μ)
    (hr : Extraction read) (hb : 0 < b.span) (hm : MeasurableSet A)
    (hl : (box u b).Local (fun X => X ∈ A))
    (hq : ∀ᵐ w ∂P, RegularAxis (f w) ∧ QuietEnds u b.span (f w))
    (hM : μ.map (read b (u,0)) = localLaw μ read b) :
    mass μ read (request u b A) = μ A := by
  have hn := code_meas (u := u) hr hb
  change localLaw μ read b (request u b A).event = _
  rw [← hM,Measure.map_apply hn (event_meas hm),
    ← hf.measure_preimage (hn (event_meas hm)).nullMeasurableSet,
    ← hf.measure_preimage hm.nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [hq] with w hw
  exact event_iff hr hb hl hw.1 hw.2

end BoxLaw

end TetrominoDeposition.Sh.Upright.Crossing
