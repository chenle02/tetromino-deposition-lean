/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.RepeatsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

/-- Deterministic order of the gaps, keeping a common reading horizon. -/
def gapOrder (O : ParentHistory) (r T : Time) : List Slot → Prop
  | [] => True
  | z::l => gapOrder O r T l ∧ lastVisit O r T l < stamp O.1.1 T z

lemma gapOrder.lower (h : gapOrder O r T l) : r ≤ lastVisit O r T l := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih => exact (ih h.1).trans h.2.le

lemma visits_order (ho : good O.1.1) (hw : w ⊆ Ioc r T)
    (hv : visits u O w i l) : gapOrder O r T l := by
  induction l generalizing w i with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨s,hs,hr,_,rfl,hl⟩ := hv
    have he : stamp O.1.1 T (slotAt O.1.1 i s) = s :=
      (arrival_of_ring ho.1 hr (hw hs).2).2
    refine ⟨ih (inter_subset_left.trans hw) hl,?_⟩
    rw [he]
    cases l with
    | nil => exact (hw hs).1
    | cons z l =>
      obtain ⟨t,ht,hq,_,rfl,_⟩ := hl
      exact ((arrival_of_ring ho.1 hq (hw ht.1).2).2).trans_lt ht.2

/-- All proposals in the assigned gaps, before either mark is tested. -/
def gapCount (O : ParentHistory) (r T : Time) : List Slot → Counts → ℕ
  | [], _ => 0
  | z::l, n => (n z.1 (stamp O.1.1 T z) - n z.1 (lastVisit O r T l)) +
      gapCount O r T l n

lemma gapCount_meas (O : ParentHistory) (r T : Time) (l : List Slot) :
    Measurable (gapCount O r T l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    have h (t : Time) : Measurable fun n : Counts => n z.1 t := (measurable_pi_apply z.1).eval
    exact ((h _).sub (h _)).add ih

lemma gapOrder.past (h : gapOrder O r T l) (hv : lastVisit O r T l ≤ v) (n : Counts) :
    gapCount O r T l (spent v n) = gapCount O r T l n := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have ha := h.2.le.trans hv
    change stamp O.1.1 T z ≤ v at hv
    rw [gapCount,gapCount,ih h.1 ha]
    simp only [spent,min_eq_left hv,min_eq_left ha]

end TetrominoDeposition.Cell
