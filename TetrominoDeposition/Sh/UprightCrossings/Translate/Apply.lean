/-
Le Chen. T:sh-order, I13e–g. D3. Collision checks and insertion with the zero time
removed. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Window
public import TetrominoDeposition.Shells.Diameter.ReadLaunch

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

open Graphical (test_forall test_imp)
open Common (plant plant_spec)

def clear (o : Origin) (X : Clock) (d : Code) : Prop :=
  ∀ t z, Added o d t z → ∀ w, ¬ Launch X.1 t w

lemma clear_iff (o : Origin) (X : Clock) (d : Code) :
    clear o X d ↔ ∀ i < d.1, ∀ j : Diameter.Occurrence,
      j.active X.1 → j.stamp X.1 ≠ o.1 + (d.2 i).1 := by
  constructor
  · intro h i hi j hj he
    have ha : Added o d (o.1+(d.2 i).1) (o.2+(d.2 i).2.1,(d.2 i).2.2) :=
      ⟨i,hi,by simp only [add_sub_cancel_left]⟩
    exact h _ _ ha _ (he ▸ j.launch X.2 hj)
  · rintro h t z ⟨i,hi,he⟩ w hw
    obtain ⟨j,hj,hj',_⟩ := Diameter.occurrence_of_launch X.2 hw
    exact h i hi j hj (by rw [hj',he]; simp)

lemma clear_meas (o : Origin) : MeasurableSet {w : Clock × Code | clear o w.1 w.2} := by
  simp only [clear_iff]
  have hm : Measurable (fun w : Clock × Code => w.1.1) :=
    measurable_subtypeVal.comp measurable_fst
  refine test_forall fun i => test_imp (measurableSet_lt measurable_const measurable_snd.fst)
    (test_forall fun j => test_imp (j.active_meas.preimage hm) ?_)
  exact (measurableSet_eq_fun (j.stamp_meas.comp hm)
    (measurable_const.add ((read_point_meas i).comp measurable_snd).fst)).compl

lemma shift_meas (z : ℤ) : Measurable (plantShift z) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  have hm := read_point_meas i
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (hm.fst.prodMk
    ((measurable_const.add hm.snd.fst).prodMk hm.snd.snd)) measurable_const

def applied (o : Origin) (X : Clock) (d : Code) : AxisZ :=
  if clear o X d then plant o.1 (plantShift o.2 d) X.1 else X.1

lemma applied_meas (o : Origin) : Measurable (uncurry (applied o)) :=
  Measurable.ite (clear_meas o)
    ((Common.plant_meas o.1).comp (((shift_meas o.2).comp measurable_snd).prodMk
      (measurable_subtypeVal.comp measurable_fst))) (measurable_subtypeVal.comp measurable_fst)

lemma applied_spec {b : Band} {d : Code} {X : Clock} {o : Origin}
    (hd : Proper b d) (h : clear o X d) :
    RegularAxis (applied o X d) ∧ ∀ t z,
      Launch (applied o X d) t z ↔ Launch X.1 t z ∨ (Added o d t z ∧ t ≠ 0) := by
  rw [applied,ite_eq_left h]
  obtain ⟨hr,he⟩ := plant_spec (u := o.1) X.2 (plant_shift_proper o.2 hd)
    (fun t z hz => h t z ((plant_shift_added o d t z).mp hz))
  refine ⟨hr,fun t z => ?_⟩
  rw [he,plant_shift_added,and_comm]

lemma applied_regular {b : Band} {d : Code} (hd : Proper b d) (o : Origin) (X : Clock) :
    RegularAxis (applied o X d) := by
  by_cases h : clear o X d
  · exact (applied_spec hd h).1
  · rw [applied,ite_eq_right h]
    exact X.2

lemma added_finite (o : Origin) (d : Code) : {u : ℝ × Tag | Added o d u.1 u.2}.Finite := by
  refine ((Set.finite_Iio d.1).image
    (fun i => (o.1 + (d.2 i).1,o.2 + (d.2 i).2.1,(d.2 i).2.2))).subset ?_
  rintro ⟨t,z⟩ ⟨i,hi,he⟩
  exact ⟨i,hi,by simp [he]⟩

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
