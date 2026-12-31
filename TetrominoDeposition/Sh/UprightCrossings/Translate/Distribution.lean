/-
Le Chen. T:sh-order, I13e–g. D3. The product law and the common density bound survive
translation. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Coupling
public import TetrominoDeposition.Sh.UprightCrossings.Translate.Transfer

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

variable {μ : Measure AxisZ} {m : Motion μ} {q : Strip}
  {V : Type} [MeasurableSpace V] {ν : Measure V} {read : Reader}
  {U : Clock → V → Points} {f g : Clock → V → Clock}
  {ι : Type} {Θ : Measure (ι → Clock)} {C : ℝ}

/-- One seed for all systems. -/
def family (f : Clock → V → Clock) (w : (ι → Clock) × V) (i : ι) := f (w.1 i) w.2

lemma family_meas (hf : Measurable (uncurry f)) : Measurable (family (ι := ι) f) :=
  Measurable.of_eval fun i => hf.comp
    (show Measurable (fun w : (ι → Clock) × V => (w.1 i,w.2)) from
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

variable [Fintype ι]

lemma ends_ae (h : Quiet μ) (hΘ : Coupled Θ μ q.core) :
    ∀ᵐ X ∂Θ, ∀ i, q.ends (X i) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [marginal_quiet h hΘ q.a i,marginal_quiet h hΘ (q.a+q.d*q.r) i]
    with X h₁ h₂ z
  exact ⟨h₁ z,h₂ z⟩

variable [IsProbabilityMeasure Θ] [IsProbabilityMeasure ν]

/-- At the deterministic time which will become absolute zero, the new
clock is quiet almost surely by domination on the entire product law. -/
lemma change_law (h : Quiet μ) (hr : Extraction read) (hq : 0 < q.d*q.r)
    (hc : Change q.home.core U f)
    (hg : Change q.core (q.points read (recover q.band read f)) g)
    (hΘ : Coupled Θ μ q.core)
    (ha : ∀ᵐ w ∂(Θ.map (m.group q)).prod ν, ∀ i, Adds (U (w.1 i) w.2) (w.1 i) (f (w.1 i) w.2))
    (hd : ((Θ.map (m.group q)).prod ν).map (family f) ≤
      ENNReal.ofReal C • Θ.map (m.group q)) :
    let B := recover q.band read f
    (∀ᵐ w ∂Θ.prod ν, ∀ i, q.nonzero read B (w.1 i) w.2 ∧
      Adds (q.points read B (w.1 i) w.2) (w.1 i) (g (w.1 i) w.2)) ∧
    (Θ.prod ν).map (family g) ≤ ENNReal.ofReal C • Θ := by
  intro B
  let Θ' := Θ.map (m.group q)
  let T := Prod.map (m.group (ι := ι) q) (id : V → V)
  have ht : MeasurePreserving T (Θ.prod ν) (Θ'.prod ν) :=
    (show MeasurePreserving (m.group q) Θ Θ' from ⟨m.group_meas q,rfl⟩).prod
      (MeasurePreserving.id ν)
  have hac : (Θ'.prod ν).map (family f) ≪ Θ' :=
    (Measure.absolutelyContinuous_of_le hd).trans Measure.smul_absolutelyContinuous
  have hquiet : ∀ᵐ Y ∂Θ', ∀ i, ∀ z, ¬ Launch (Y i).1 (-q.a) z :=
    ae_all_iff.mpr (marginal_quiet h (m.coupled h hΘ) (-q.a))
  have hq' := ae_of_ae_map (family_meas hc.meas).aemeasurable (hac.ae_le hquiet)
  have hgood : ∀ᵐ w ∂Θ.prod ν, ∀ i, q.nonzero read B (w.1 i) w.2 ∧
      Adds (q.points read B (w.1 i) w.2) (w.1 i) (g (w.1 i) w.2) ∧
      m.undo q (family f (T w) i) = family g w i := by
    filter_upwards [ht.quasiMeasurePreserving.ae hq',ht.quasiMeasurePreserving.ae ha,
      (Measure.quasiMeasurePreserving_fst (ν := ν)).ae (ends_ae h hΘ)] with w hw hA hX i
    have hn := avoids_of_output (m := m) hr hq hc (hX i) (hA i) (hw i)
    have he := transfer (m := m) hr hq hc hg (hX i) hn (hA i)
    exact ⟨hn,he.1,m.undo_eq q he.2.1⟩
  refine ⟨hgood.mono (fun _ hw i => ⟨(hw i).1,(hw i).2.1⟩),?_⟩
  have he : family g =ᵐ[Θ.prod ν] m.revertGroup q ∘ family f ∘ T :=
    hgood.mono fun _ hw => funext fun i => (hw i).2.2.symm
  rw [Measure.map_congr he,← Measure.map_map (m.revertGroup_meas q)
    ((family_meas hc.meas).comp ht.measurable),← Measure.map_map (family_meas hc.meas)
    ht.measurable,ht.map_eq]
  refine (Measure.map_mono hd (m.revertGroup_meas q)).trans ?_
  rw [Measure.map_smul _ (m.revertGroup_meas q).aemeasurable,(m.reverse_law h hΘ).map_eq]

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
