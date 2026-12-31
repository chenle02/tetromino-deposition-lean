/-
Le Chen. T:sh-order, I13e–g. D3. Move a valid trajectory and its marked uses between
coordinate systems. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Window
public import TetrominoDeposition.Sh.UprightAddition.Slide
public import TetrominoDeposition.Shells.Interior.SpatialValid
public import TetrominoDeposition.Shells.Variables.Passive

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

open PanelShift Interior

/-- The axes agree at all times, including the two cuts at absolute and relative zero. -/
def aligned (q : Strip) (X Y : AxisZ) : Prop :=
  ∀ t i e, Launch Y t (i,e) ↔ Launch X (t+q.a) (i+q.z,e)

def away (q : Strip) (p : History) := shiftPath (-q.z) (carry q.a p)
def back (q : Strip) (p : History) := carry (-q.a) (shiftPath q.z p)

variable {q : Strip} {X Y : AxisZ} {p : History} {t : ℝ} {z : Tag}

lemma aligned.away (h : aligned q X Y) (hp : p.Valid Y none) : (q.away p).Valid X none := by
  have h' : ∀ s, time p.first ≤ s → s ≤ time p.last → ∀ w : Tag,
      Launch Y s w ↔ Launch (shiftAxis q.z X) (s+q.a) w := by
    rintro s _ _ ⟨i,e⟩
    rw [shift_launch,h]
  have hv := Addition.translate_segment h' hp (Variables.before_le _) (Variables.le_after _)
  simpa only [Strip.away,shift_inverse] using shift_valid hv (-q.z)

lemma aligned.back (h : aligned q X Y) (hp : p.Valid X none) : (q.back p).Valid Y none := by
  have hv := shift_valid hp q.z
  refine Addition.translate_segment ?_ hv (Variables.before_le _) (Variables.le_after _)
  rintro s _ _ ⟨i,e⟩
  rw [shift_launch,h,neg_add_cancel_right]

lemma shift_pay (d : ℤ) (p : History) : pay (shiftPath d p) = pay p := by
  have he : Bar.actionReward ∘ shiftDecision d = Bar.actionReward := by
    funext u
    cases u with
    | mk post tag move => cases tag <;> rfl
  simp only [pay,Bar.historyReward,shiftPath,List.map_map,he]

lemma cost_away (q : Strip) (v : ℝ) (p : History) : cost v (q.away p) = cost v p := by
  rw [away,cost,cost,shift_pay,Trace.Meet.translate_pay]
  exact congrArg (fun t => v*t-pay p) (carry_duration q.a p)

lemma cost_back (q : Strip) (v : ℝ) (p : History) : cost v (q.back p) = cost v p := by
  rw [back,cost,cost,Trace.Meet.translate_pay,shift_pay,carry_duration]
  rfl

lemma uses_back (q : Strip) (hu : p.Uses t z) :
    (q.back p).Uses (t-q.a) (z.1-q.z,z.2) := by
  obtain ⟨d,hd,ht,hz⟩ := hu
  refine ⟨PanelShift.entry (-q.a) (shiftDecision q.z d),List.mem_map_of_mem
    (List.mem_map_of_mem hd),?_,?_⟩
  · change time d.post + -q.a = t-q.a
    rw [ht,sub_eq_add_neg]
  · simp only [PanelShift.entry,shiftDecision,hz,Option.map_some]

lemma away_finish (q : Strip) (p : History) : (q.away p).finish = p.finish + q.z := by
  rw [away,shift_finish,Addition.finish_carry,sub_neg_eq_add]

lemma away_first (q : Strip) (p : History) :
    time (q.away p).first = time p.first + q.a := rfl

lemma back_first (q : Strip) (p : History) :
    time (q.back p).first = time p.first - q.a := (sub_eq_add_neg _ _).symm

lemma back_last (q : Strip) (p : History) :
    time (q.back p).last = time p.last - q.a := (sub_eq_add_neg _ _).symm

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
