/-
Le Chen. T:sh-order, I13e–g. D3. Clock shifts, the lost cut and the inverse on quiet
inputs. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.History
public import TetrominoDeposition.Sh.UprightCrossings.ClockSupply
public import TetrominoDeposition.Sh.UprightAddition.Sample
public import TetrominoDeposition.Shells.Lines.Records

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

structure Motion (μ : Measure AxisZ) where
  act : ℝ → ℤ → AxisZ → AxisZ
  pres : ∀ a z, MeasurePreserving (act a z) μ μ
  regular : ∀ a z X, RegularAxis X → RegularAxis (act a z X)
  launch : ∀ a z X, RegularAxis X → ∀ t i e, Launch (act a z X) t (i,e) ↔
    t ≠ 0 ∧ Launch X (t+a) (i+z,e)

universe u

lemma motion {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Graphical.Counts} (h : Graphical.Clocks P N) :
    Nonempty (Motion (Addition.pairLaw P N)) := by
  obtain ⟨C,_,hr,hl⟩ := axisShift.{u}
  exact ⟨⟨C,fun a z => (hl 1 Ω P N (fun _ => full) (Trace.Meet.edge_clocks h) a z).1,
    fun a z X hx => (hr a z X hx).1,fun a z X hx => (hr a z X hx).2⟩⟩

variable {μ : Measure AxisZ} (m : Motion μ) (q : Strip)

def Motion.turn (a : ℝ) (z : ℤ) (X : Clock) : Clock :=
  ⟨m.act a z X.1,m.regular a z _ X.2⟩

lemma Motion.turn_meas (a : ℝ) (z : ℤ) : Measurable (m.turn a z) :=
  measurable_comap_iff.mpr ((m.pres a z).measurable.comp measurable_subtypeVal)

def Motion.pull (X : Clock) := m.turn q.a q.z X
def Motion.undo (X : Clock) := m.turn (-q.a) (-q.z) X

lemma Motion.pull_meas : Measurable (m.pull q) := m.turn_meas _ _
lemma Motion.undo_meas : Measurable (m.undo q) := m.turn_meas _ _

lemma Motion.pull_law {θ : Measure Clock} (h : θ.map Subtype.val = μ) :
    MeasurePreserving (m.pull q) θ θ := by
  refine ⟨m.pull_meas q,Lines.clock_law ?_⟩
  rw [Measure.map_map measurable_subtypeVal (m.pull_meas q)]
  change θ.map (m.act q.a q.z ∘ Subtype.val) = _
  rw [← Measure.map_map (m.pres _ _).measurable measurable_subtypeVal,h,(m.pres _ _).map_eq]

lemma Motion.pull_launch (X : Clock) (t : ℝ) (i : ℤ) (e : Bool) :
    Launch (m.pull q X).1 t (i,e) ↔ t ≠ 0 ∧ Launch X.1 (t+q.a) (i+q.z,e) :=
  m.launch _ _ _ X.2 _ _ _

lemma Motion.align {X : Clock} (h : ∀ z, ¬ Launch X.1 q.a z) :
    aligned q X.1 (m.pull q X).1 := by
  intro t i e
  rw [m.pull_launch]
  refine and_iff_right_of_imp fun h' ht => ?_
  rw [ht,zero_add] at h'
  exact h _ h'

lemma Motion.undo_eq {X Y : Clock} (h : aligned q X.1 Y.1) : m.undo q Y = X := by
  apply Subtype.ext
  apply Lines.launch_ext (m.undo q Y).2 X.2
  rintro t ⟨i,e⟩
  change Launch (m.act (-q.a) (-q.z) Y.1) t (i,e) ↔ _
  rw [m.launch _ _ _ Y.2,h,neg_add_cancel_right,neg_add_cancel_right]
  exact and_iff_right_of_imp fun h' ht => Selected.zero_quiet _ _ (ht ▸ h')

lemma Motion.undo_pull {X : Clock} (h : ∀ z, ¬ Launch X.1 q.a z) : m.undo q (m.pull q X) = X :=
  m.undo_eq q (m.align q h)

lemma Motion.pull_read {read : Reader} (hr : Extraction read) (hq : 0 < q.d*q.r) (X : Clock) :
    read q.band (q.a,q.z) X.1 = read q.band (0,0) (m.pull q X).1 := by
  have h := (hr q.band hq).2
  refine Common.proper_ext (h _ _ X.2).1 (h _ _ (m.pull q X).2).1 fun t z => ?_
  rw [(h _ _ X.2).2.1,read_zero hr hq (m.pull q X)]
  refine and_congr_right fun ht => and_congr_right fun _ => ?_
  rw [m.pull_launch,and_iff_right ht.1.ne',add_comm q.a,add_comm q.z]

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
