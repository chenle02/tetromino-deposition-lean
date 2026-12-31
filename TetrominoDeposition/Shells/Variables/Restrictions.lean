/-
Le Chen. Independence of the two restrictions on every signed slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Intervals
public import TetrominoDeposition.Shells.Variables.Pairs
public import TetrominoDeposition.Cell.HalfSwapLaw
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Graphical (Counts)
open Cell (Tag Observation RecordZ AxisZ Copies stored)

lemma crop_meas (I : Band) : Measurable (crop I) := by
  unfold crop
  fun_prop

lemma side_meas {A : Type} [MeasurableSpace A] (b : Bool) :
    Measurable (side (A := A) b) := by
  cases b
  · exact measurable_snd
  · exact measurable_fst

def readHalf (I : Band) (x : AxisZ) := crop I (side I.1 x)

lemma half_meas (I : Band) : Measurable (readHalf I) :=
  (crop_meas I).comp (side_meas _)

lemma band_meas (I : Band) : Measurable (readBand I) :=
  ((half_meas I).comp measurable_fst).prodMk ((half_meas I).comp measurable_snd)

def fromRegion (I : Band) (r : Observation → ℕ) : RecordZ := fun p t =>
  r (p, (inner I).toNNReal, (inner I).toNNReal + min t (span I).toNNReal)

lemma region_crop (I : Band) (x : Cell.ClockField) (hm : ∀ p, Monotone (x p)) :
    fromRegion I (Cell.region (fun _ => interval I) x) = crop I (Cell.storeField x) := by
  funext p t
  have le : (inner I).toNNReal ≤ (inner I).toNNReal + min t (span I).toNNReal :=
    le_self_add
  have sub : Ioc (inner I).toNNReal ((inner I).toNNReal + min t (span I).toNNReal)
      ⊆ interval I :=
    Ioc_subset_Ioc_right (by rw [outer_nn]; gcongr; apply min_le_right)
  simp only [fromRegion, Cell.region, le, sub, and_self, ite_true, crop,
    Cell.storeField, Int.ofNat_sub (hm p le)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

lemma stored_probability (h : MarkedClocks α P N B) :
    IsProbabilityMeasure (P.map (stored N B)) :=
  (Measure.isProbabilityMeasure_map_iff (Cell.stored_meas h).aemeasurable).mpr inferInstance

lemma crops_independent (h : MarkedClocks α P N B) (b : Bool) :
    iIndepFun (fun j : ℕ => crop (b,j)) (P.map (stored N B)) := by
  have := stored_probability h
  rw [← indep_pull (show MeasurePreserving (stored N B) P (P.map (stored N B)) from
    ⟨Cell.stored_meas h,rfl⟩) (fun j => crop_meas (b,j))]
  have hi := Cell.regions_independent h (A := fun (j : ℕ) (_ : Tag) => interval (b,j))
    (fun _ => intervals_disjoint b)
  refine iIndepFun.congr ?_ (hi.comp (fun j => fromRegion (b,j))
    (fun j => by unfold fromRegion; fun_prop))
  intro j
  filter_upwards [Cell.field_paths h] with ω hω
  exact region_crop _ _ (fun p => (hω p).2)

theorem bands_independent (h : MarkedClocks α P N B) :
    let Q := P.map (stored N B)
    iIndepFun readBand ((Q.prod Q).prod (Q.prod Q)) := by
  have := stored_probability h
  exact together_indep half_meas (copy_indep (g := fun b j => crop (b,j))
    (fun b j => crop_meas (b,j)) (crops_independent h))

end TetrominoDeposition.Shells.Variables
