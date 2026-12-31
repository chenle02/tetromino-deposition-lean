/-
Le Chen. T:sh-order, I13e–g. D3. Rotate the shared clocks independently of the joint
exterior. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Agreement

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

variable {μ : Measure AxisZ} (m : Motion μ) {ι : Type} {Θ : Measure (ι → Clock)}

def Motion.group (q : Strip) (X : ι → Clock) (i : ι) : Clock := m.pull q (X i)
def Motion.revertGroup (q : Strip) (X : ι → Clock) (i : ι) : Clock := m.undo q (X i)

lemma Motion.group_meas (q : Strip) : Measurable (m.group (ι := ι) q) :=
  Measurable.of_eval fun i => (m.pull_meas q).comp (measurable_pi_apply i)

lemma Motion.revertGroup_meas (q : Strip) : Measurable (m.revertGroup (ι := ι) q) :=
  Measurable.of_eval fun i => (m.undo_meas q).comp (measurable_pi_apply i)

variable {q : Strip}

lemma marginal_quiet (h : Quiet μ) (hc : Coupled Θ μ q.core) (s : ℝ) (i : ι) :
    ∀ᵐ X ∂Θ, ∀ z, ¬ Launch (X i).1 s z := by
  have hm := h s
  rw [← hc.marginal i] at hm
  have he : Measurable (fun X : ι → Clock => (X i).1) :=
    measurable_subtypeVal.comp (measurable_pi_apply i)
  filter_upwards [ae_of_ae_map he.aemeasurable hm] with X hx
  exact (Lines.still_iff reader_extract (X i).2).mp hx

lemma Motion.reverse_law [Fintype ι] (h : Quiet μ) (hc : Coupled Θ μ q.core) :
    MeasurePreserving (m.revertGroup q) (Θ.map (m.group q)) Θ := by
  refine ⟨m.revertGroup_meas q,?_⟩
  rw [Measure.map_map (m.revertGroup_meas q) (m.group_meas q)]
  refine (Measure.map_congr ?_).trans (Measure.map_id (μ := Θ))
  filter_upwards [ae_all_iff.mpr (marginal_quiet h hc q.a)] with X hx
  exact funext fun i => m.undo_pull q (hx i)

/-- The independent core witness is drawn in relative coordinates. Undo its
shift before applying the old joint realization, then recenter all systems. -/
lemma Motion.coupled (h : Quiet μ) (hc : Coupled Θ μ q.core) :
    Coupled (Θ.map (m.group q)) μ q.home.core := by
  constructor
  · intro i
    have hm : Measurable (fun X : ι → Clock => (X i).1) :=
      measurable_subtypeVal.comp (measurable_pi_apply i)
    rw [Measure.map_map hm (m.group_meas q)]
    change Θ.map (m.act q.a q.z ∘ (fun X => (X i).1)) = μ
    rw [← Measure.map_map (m.pres _ _).measurable hm,hc.marginal,(m.pres _ _).map_eq]
  obtain ⟨θ,hθ,Y,_,ν,hν,J,E,hμ,hJ,hE,hΘ,hs⟩ := hc.split
  let R : Clock × Y → Clock × Y := Prod.map (m.undo q) id
  have hr : MeasurePreserving R (θ.prod ν) (θ.prod ν) :=
    (m.undo_law q hμ).prod (MeasurePreserving.id ν)
  let F := m.group q ∘ J ∘ R
  let L := m.group q ∘ E
  refine ⟨θ,hθ,Y,inferInstance,ν,hν,F,L,hμ,(m.group_meas q).comp (hJ.comp hr.measurable),
    (m.group_meas q).comp hE,?_,?_⟩
  · unfold F
    rw [← Measure.map_map (m.group_meas q) (hJ.comp hr.measurable),
      ← Measure.map_map hJ hr.measurable,hr.map_eq,hΘ]
  · filter_upwards [hr.quasiMeasurePreserving.ae hs,
      (Measure.quasiMeasurePreserving_fst (ν := ν)).ae (quiet_clock h hμ (-q.a))]
        with w hw hw' i
    have hh := m.core_agree (q := q) (X := J (R w) i) (Y := m.undo q w.1) (hw i).1
    rw [m.pull_undo q hw'] at hh
    exact ⟨hh,m.off_agree (q := q) (X := J (R w) i) (Y := E w.2 i) (hw i).2⟩

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
