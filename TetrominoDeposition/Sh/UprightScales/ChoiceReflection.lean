/-
Le Chen. I4a, following SQ1 Q4c. Reflection interchanges the extreme starts. The integral
formula is adapted from Ages/PickedCost. Adapted from Sh/Scales/ChoiceReflection.lean for the
upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceReader
public import TetrominoDeposition.Ages.PickedCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales.Control

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

variable {Z : Ω → ℤ} {g : ℤ → ℝ}

omit [IsProbabilityMeasure P] in
lemma site_cost_sum (hz : AEMeasurable Z P)
    (hi : Integrable (fun ω => g (Z ω)) P) :
    HasSum (fun i => P.real {ω | Z ω = i} * g i)
      (∫ ω, g (Z ω) ∂P) := by
  have hm : Measurable g := measurable_of_countable g
  have hg : Integrable g (P.map Z) :=
    (integrable_map_measure hm.aestronglyMeasurable hz).mpr hi
  have hs : HasSum (fun i => (P.map Z).real {i} * g i)
      (∫ i, g i ∂P.map Z) := by
    rw [← Measure.sum_smul_dirac (P.map Z)] at hg
    simpa only [integral_smul_measure,integral_dirac,Measure.sum_smul_dirac,
      measureReal_def,smul_eq_mul] using hasSum_integral_measure hg
  rw [integral_map hz hm.aestronglyMeasurable] at hs
  simpa only [measureReal_def,Measure.map_apply_of_aemeasurable hz (measurableSet_singleton _),
    show ∀ i, Z ⁻¹' {i} = {ω | Z ω = i} from fun _ => rfl] using hs

def closeAt (r : Time) (B : ℝ) (F : AnchorField) (i : ℤ) : Prop :=
  0 ≤ (F 0 (initialWindow r)).1 i ∧
    (F 0 (initialWindow r)).2 .output 0 ≤ (F 0 (initialWindow r)).1 i + B

lemma closeAt_iff {n : Counts} (hn : good n) (r : Time) (B : ℝ) (i : ℤ) :
    closeAt r B (anchorField (3/4) n) i ↔ near r B n i := by
  simp only [closeAt,anchorField,zero_add,pairValue,initialWindow,near]
  cases h : best (3/4) n full 0 r i 0 with
  | bot => simp
  | coe a =>
    obtain ⟨cs,_,ha⟩ := best_word hn h
    have hp : 0 ≤ a := by
      rw [ha]
      exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Nat.cast_nonneg _)).trans
        (reward_bounds (by constructor <;> norm_num) cs).1
    simp [hp]

lemma closeAt_meas (r : Time) (B : ℝ) (i : ℤ) :
    MeasurableSet {F | edge true (closeAt r B F) i} := by
  have h (j : ℤ) : MeasurableSet {F | closeAt r B F j} := by
    have hf : Measurable fun F : AnchorField => (F 0 (initialWindow r)).1 j :=
      measurable_id.eval.eval.fst.eval
    exact (measurableSet_le measurable_const hf).inter
      (measurableSet_le (Path.Diagram.output_meas _ _ _) (hf.add measurable_const))
  simp only [edge,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  exact (h i).inter (MeasurableSet.iInter fun j => (h j).compl.union (MeasurableSet.const _))

lemma reflected {n : Counts} (hn : good n) (r : Time) (B : ℝ) (i : ℤ) :
    edge true (closeAt r B (reflectField (anchorField (3/4) n))) i ↔
      edge false (near r B n) (-i) := by
  have h (j : ℤ) : closeAt r B (reflectField (anchorField (3/4) n)) j ↔ near r B n (-j) := by
    rw [← closeAt_iff hn]
    simp only [closeAt,reflectField,neg_zero]
  simp only [edge,h,Bool.false_eq_true,↓reduceIte]
  refine and_congr_right fun _ => ⟨fun H j hj => ?_,fun H j hj => ?_⟩
  · have e := H (-j) (by simpa using hj)
    omega
  · exact neg_le_neg_iff.mp (H (-j) hj)

lemma edge_mean (hi : Inputs.{u}) (hn : Clocks P N) {r : Time} {B : ℝ} {U V : Ω → ℤ}
    (hu : Measurable U) (hv : Measurable V)
    (hl : ∀ᵐ ω ∂P, edge false (near r B (N ω)) (U ω))
    (hr : ∀ᵐ ω ∂P, edge true (near r B (N ω)) (V ω))
    (hu' : Integrable (fun ω => (U ω : ℝ)) P) (hv' : Integrable (fun ω => (V ω : ℝ)) P) :
    (∫ ω, (V ω : ℝ) ∂P) = -(∫ ω, (U ω : ℝ) ∂P) := by
  have law := (hi.1.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω P N hn).2.2.1
  have e (i : ℤ) : P.real {ω | -U ω = i} = P.real {ω | V ω = i} := by
    have he := law.measure_mem_eq (closeAt_meas r B i)
    apply congrArg ENNReal.toReal
    refine Eq.trans (measure_congr ?_) (he.trans (measure_congr ?_))
    · filter_upwards [hl,hi.1.1.2 Ω P N hn] with ω hx ho
      change -U ω = i ↔ edge true (closeAt r B (reflectField (anchorField (3/4) (N ω)))) i
      rw [reflected ho.1,neg_eq_iff_eq_neg]
      exact ⟨fun h => h ▸ hx,edge_unique hx⟩
    · filter_upwards [hr,hi.1.1.2 Ω P N hn] with ω hx ho
      change edge true (closeAt r B (anchorField (3/4) (N ω))) i ↔ V ω = i
      rw [show closeAt r B (anchorField (3/4) (N ω)) = near r B (N ω) from
        funext fun j => propext (closeAt_iff ho.1 _ _ j)]
      exact ⟨edge_unique hx,fun h => h ▸ hx⟩
  have hneg : Integrable (fun ω => ((-U ω : ℤ) : ℝ)) P := by
    simp only [Int.cast_neg]
    exact hu'.neg
  have hs := site_cost_sum (g := fun i => (i:ℝ)) (Z := fun ω => -U ω)
    hu.neg.aemeasurable hneg
  simp only [e,Int.cast_neg,integral_neg] at hs
  exact (site_cost_sum (g := fun i => (i:ℝ)) hv.aemeasurable hv').unique hs

end TetrominoDeposition.Sh.UprightScales.Control
