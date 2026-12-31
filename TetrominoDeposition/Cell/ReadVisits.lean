/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.VisitEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

def readVisits (u : ℝ) (r T : Time) (y : ℤ) (p : ParentHistory) :=
  Graphical.pick (visitEvent u r T y p) id []

lemma readVisits_fiber (u : ℝ) (r T : Time) (y : ℤ) (l : List Slot) :
    MeasurableSet {p | readVisits u r T y p = l} := by
  let : MeasurableSpace (List Slot) := ⊤
  have hm : Measurable (readVisits u r T y) :=
    measurable_pick (f:=fun _ => id) (a:=fun _ => []) (visitEvent_meas u r T y)
      (fun _ => measurable_const) measurable_const
  exact hm (t:={l}) trivial

lemma readVisits_spec (hp : good O.1.1) (u : ℝ) (r T : Time) (y : ℤ) (l : List Slot) :
    visits u O (Ioc r T) y l ↔ readVisits u r T y O = l := by
  have hw : Ioc r T ⊆ Iic T := fun _ h => h.2
  have he (m : List Slot) : visitEvent u r T y O m ↔ visits u O (Ioc r T) y m := by
    simp only [visitEvent,parentInputAt,readChoices_eq hp]
    exact visits_iff hp hw
  obtain ⟨m,hm⟩ := visits_exists hp hw u y
  have ha : readVisits u r T y O = m :=
    Graphical.pick_eq (p:=visitEvent u r T y O) id []
      ⟨(he m).mpr hm,fun a h => visits_unique ((he a).mp h) hm⟩
  rw [ha]
  exact ⟨visits_unique hm,fun h => h ▸ hm⟩

lemma visit_word (hp : good O.1.1) (u : ℝ) (r T : Time) (y : ℤ) :
    visits u O (Ioc r T) y (readVisits u r T y O) :=
  (readVisits_spec hp u r T y _).mpr rfl

end TetrominoDeposition.Cell
