/-
Le Chen. T:sh-order, I13e–g. D3. One reader and one seed law for all origins. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Pass

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

variable {μ : Measure AxisZ} {read : Reader} {q : Strip} {δ e H η σ C : ℝ}

/-- A single draw is recovered at (0,0). The only dependence on the
new origin is in reading the input and shifting the resulting points. -/
theorem uniform (m : Motion μ) (h : Quiet μ) (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hb : q.home.basic μ δ e H η σ C) :
    ∃ (V : Type) (_ : MeasurableSpace V) (ν : Measure V) (_ : IsProbabilityMeasure ν)
      (draw : Code → V → Code), Measurable (uncurry draw) ∧
      ∀ (a : ℝ) (z : ℤ), ({q with a := a, z := z} : Strip).kernel read ν draw μ δ e H η σ C := by
  obtain ⟨V,_,ν,hν,U,f,hc,ht,hb⟩ := hb
  let B := recover q.band read f
  have hm : Measurable (uncurry B) := recover_meas hr hq hc.meas
  refine ⟨V,inferInstance,ν,hν,B,hm,?_⟩
  intro a z
  let p := {q with a := a, z := z}
  have hp : 0 < p.d*p.r := hq
  obtain ⟨g,hg⟩ := change (q := p) hr hp hm (recover_proper hr hq f)
  refine ⟨g,hg,recover_true (q := p) hr hp hc ht,?_⟩
  intro ι _ hi Θ _ hΘ
  have hμ : IsProbabilityMeasure (Θ.map (m.group p)) :=
    (Measure.isProbabilityMeasure_map_iff (m.group_meas p).aemeasurable).mpr inferInstance
  obtain ⟨ha,hd,G,hG,hmass,hl,hcore,hs⟩ :=
    hb ι hi (Θ.map (m.group p)) (m.coupled (q := p) h hΘ)
  obtain ⟨ha',hd'⟩ := change_law (q := p) (m := m) h hr hp hc hg hΘ ha hd
  have hn : ∀ᵐ w ∂Θ.prod ν, ∀ i, p.nonzero read B (w.1 i) w.2 :=
    ha'.mono fun _ hw i => (hw i).1
  refine ⟨ha'.mono (fun _ hw i => ⟨(hw i).1.eq,(hw i).2⟩),hd',screen m p read B ν G,
    screen_meas hr hp hm hG,?_,screen_local hr hp hl,screen_agree hcore,?_⟩
  · rw [screen_mass h hΘ hn hG]
    exact hmass
  · intro k hk
    obtain ⟨A,hmA,hA,hbound⟩ := hs k hk
    refine ⟨pass m p read B A,pass_meas hr hp hm hmA,
      pass_success (m := m) (q := p) hr hp hc hg hA,?_⟩
    rintro X ⟨hel,hX⟩ l hallowed
    rw [pass_mass hel]
    exact hbound _ hX l hallowed

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
