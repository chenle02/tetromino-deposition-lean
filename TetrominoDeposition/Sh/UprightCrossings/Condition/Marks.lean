/-
Le Chen. T:sh-order, I13e–g. Checking the colour on a finite code. Book, Chapter 20.
Adapts Sh.AnchorCrossings.Condition.Marks.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Condition.Read
public import TetrominoDeposition.Sh.Physical
public import TetrominoDeposition.Cell.Uncoloured
public import TetrominoDeposition.Shells.AxisShift.Quiet
public import TetrominoDeposition.Shells.Variables.SiteClocks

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

def onlyTrue (d : Code) : Prop := ∀ i < d.1, (d.2 i).2.2 = true

lemma onlyTrue_meas : MeasurableSet {d | onlyTrue d} :=
  test_forall fun i => test_imp (measurableSet_lt measurable_const measurable_fst)
    (measurableSet_eq_fun (read_point_meas i).snd.snd measurable_const)

lemma onlyTrue.added {d : Code} (h : onlyTrue d) {o : Origin} {t : ℝ} {z : Tag}
    (ht : Added o d t z) :
    z.2 = true := by
  obtain ⟨i,hi,he⟩ := ht
  simpa only [he] using h i hi

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {b : Band} {read : Reader}

abbrev record (N : Ω → Counts) := Cell.stored N (fun _ => full)

lemma marked (h : Clocks P N) : MarkedClocks 1 P N (fun _ => full) :=
  Cell.all_true (physicalInputs Ω P N h (1,true) (Or.inr rfl))

/-- On sampled clocks, even a box that crosses zero has only true marks.
Transfer this finite test instead of asserting measurability of regularity. -/
lemma read_true (h : Clocks P N) (hr : Extraction read) (hb : 0 < b.span) (u : ℝ) :
    ∀ᵐ X ∂(P.map (record N)).prod (P.map (record N)), onlyTrue (read b (u,0) X) := by
  have hm : Measurable (record N) := Cell.stored_meas (marked h)
  rw [Measure.map_prod_map _ _ hm hm]
  refine (ae_map_iff (hm.prodMap hm).aemeasurable
    (onlyTrue_meas.preimage (code_meas (u := u) hr hb))).mpr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (regular_ae h),
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (regular_ae h)] with w h₁ h₂
  let X := Prod.map (record N) (record N) w
  have hx : RegularAxis X := ⟨N w.1,N w.2,full,full,h₁,h₂,rfl⟩
  let d := read b (u,0) X
  intro i hi
  have ha : Holds d (d.2 i).1 (d.2 i).2 := ⟨i,hi,rfl⟩
  have hl := (((hr b hb).2 (u,0) X hx).2.1 _ _).mp ha
  have hk := hl.2.2
  change Launch (Cell.storeField (Cell.fieldOf (N w.1) full),
    Cell.storeField (Cell.fieldOf (N w.2) full)) _ (_, (d.2 i).2.2) at hk
  rw [Variables.launch_stored,Cell.stream_ring h₁,Cell.stream_ring h₂] at hk
  split at hk <;> exact hk.2.symm

end BoxLaw

end TetrominoDeposition.Sh.Upright.Crossing
