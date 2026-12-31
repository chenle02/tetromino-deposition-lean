/-
Le Chen. T:sh-order, I13e–g. D3. Core and exterior agreement after a common shift. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Motion
import Mathlib.Tactic.Linarith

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

variable {μ : Measure AxisZ} {q : Strip} {X Y : Clock} {t : ℝ} {i : ℤ}

lemma time_iff : t ∈ Icc q.home.core.lo q.home.core.hi ↔
    t+q.a ∈ Icc q.core.lo q.core.hi := by
  change 0 ≤ t ∧ t ≤ 0+q.d*q.r ↔ q.a ≤ t+q.a ∧ t+q.a ≤ q.a+q.d*q.r
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma space_iff : i ∈ q.home.core.sites ↔ i+q.z ∈ q.core.sites := by
  rw [home_site,sites,add_sub_cancel_right]

variable (m : Motion μ)

lemma Motion.core_agree (h : Agree q.core X.1 Y.1) :
    Agree q.home.core (m.pull q X).1 (m.pull q Y).1 := by
  rintro t ht ⟨i,e⟩ hi
  rw [m.pull_launch,m.pull_launch]
  exact and_congr_right fun _ => h _ (time_iff.mp ht) _ (space_iff.mp hi)

lemma Motion.off_agree (h : Lines.AgreeOff q.core X.1 Y.1) :
    Lines.AgreeOff q.home.core (m.pull q X).1 (m.pull q Y).1 := by
  rintro t ⟨i,e⟩ hi
  rw [m.pull_launch,m.pull_launch]
  exact and_congr_right fun _ => h _ _ fun hf =>
    hi ⟨time_iff.mpr hf.1,space_iff.mpr hf.2⟩

lemma Motion.whole_agree (h : Agree q.whole X.1 Y.1) :
    Agree q.home.whole (m.pull q X).1 (m.pull q Y).1 := by
  rintro t ht ⟨i,e⟩ _
  rw [m.pull_launch,m.pull_launch]
  exact and_congr_right fun _ => h _ (time_iff (q := q) |>.mp ht) _ trivial

lemma Motion.core_of_agree (hx : ∀ z, ¬ Launch X.1 q.a z) (hy : ∀ z, ¬ Launch Y.1 q.a z)
    (h : Agree q.home.core (m.pull q X).1 (m.pull q Y).1) : Agree q.core X.1 Y.1 := by
  rintro t ht ⟨i,e⟩ hi
  have ht' : t-q.a ∈ Icc q.home.core.lo q.home.core.hi :=
    time_iff.mpr (by rwa [sub_add_cancel])
  have hi' : i-q.z ∈ q.home.core.sites :=
    space_iff.mpr (by rw [sub_add_cancel]; exact hi)
  have he := h _ ht' (i-q.z,e) hi'
  rw [m.align q hx,m.align q hy,sub_add_cancel,sub_add_cancel] at he
  exact he

lemma Motion.undo_law (q : Strip) {θ : Measure Clock} (h : θ.map Subtype.val = μ) :
    MeasurePreserving (m.undo q) θ θ := by
  refine ⟨m.undo_meas q,Lines.clock_law ?_⟩
  rw [Measure.map_map measurable_subtypeVal (m.undo_meas q)]
  change θ.map (m.act (-q.a) (-q.z) ∘ Subtype.val) = _
  rw [← Measure.map_map (m.pres _ _).measurable measurable_subtypeVal,h,(m.pres _ _).map_eq]

lemma Motion.pull_undo (q : Strip) (h : ∀ z, ¬ Launch X.1 (-q.a) z) :
    m.pull q (m.undo q X) = X := by
  apply Subtype.ext
  apply Lines.launch_ext (m.pull q (m.undo q X)).2 X.2
  rintro t ⟨i,e⟩
  rw [m.pull_launch]
  change (t ≠ 0 ∧ Launch (m.act (-q.a) (-q.z) X.1) _ _) ↔ _
  rw [m.launch _ _ _ X.2,add_neg_cancel_right,add_neg_cancel_right]
  refine ⟨fun h => h.2.2,fun ht => ⟨fun hz => Selected.zero_quiet _ _ (hz ▸ ht),?_,ht⟩⟩
  intro he
  exact h (i,e) ((eq_neg_of_add_eq_zero_left he) ▸ ht)

lemma quiet_clock (hq : Quiet μ) {θ : Measure Clock} (h : θ.map Subtype.val = μ) (s : ℝ) :
    ∀ᵐ X ∂θ, ∀ z, ¬ Launch X.1 s z := by
  have hm := hq s
  rw [← h] at hm
  filter_upwards [ae_of_ae_map measurable_subtypeVal.aemeasurable hm] with X hx
  exact (Lines.still_iff reader_extract X.2).mp hx

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
