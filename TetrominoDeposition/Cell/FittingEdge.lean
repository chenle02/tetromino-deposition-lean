/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MeetingHits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

/-- Use the rightmost m descendants. Their total weight already equals
the clipped descendant count. Only count paths that fit inside Λ. -/
def fitting (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) : Set ParentHistory :=
  {p | readAncestor u r T p i = 0 ∧ readAncestor u r T p (i+m) ≠ 0 ∧
    ∀ z ∈ readVisits u r T i p, z.1 ∈ Λ}

lemma fitting_meas (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    MeasurableSet (fitting u r T m Λ i) := by
  have hm := readAncestor_meas u r T
  have ha (j : ℤ) : MeasurableSet {p | readAncestor u r T p j = 0} :=
    measurableSet_eq_fun hm.eval measurable_const
  suffices h : MeasurableSet {p | ∀ z ∈ readVisits u r T i p, z.1 ∈ Λ} from
    (ha i).inter ((ha (i+m)).compl.inter h)
  let : MeasurableSpace (List Slot) := ⊤
  let : MeasurableSingletonClass (List Slot) := ⟨fun _ => trivial⟩
  have hv : Measurable (readVisits u r T i) := measurable_to_countable'
    (readVisits_fiber u r T i)
  exact hv (t:={l | ∀ z ∈ l, z.1 ∈ Λ}) trivial

def fitTotal (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (p : ParentHistory) :=
  ∑ i ∈ Λ, eventUnit (p ∈ fitting u r T m Λ i)

lemma fitTotal_meas (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) :
    Measurable (fitTotal u r T m Λ) :=
  Finset.measurable_fun_sum _ fun _ _ => eventUnit_meas (fitting_meas _ _ _ _ _ _)

lemma fitTotal_card (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (p : ParentHistory) :
    fitTotal u r T m Λ p = ((Λ.filter (fun i => p ∈ fitting u r T m Λ i)).card : ℝ) := by
  simp [fitTotal,eventUnit]

lemma fitting_spec (ho : good O.1.1) (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    O ∈ fitting u r T m Λ i ↔ i ∈ markedEdge (descendants u r T O) m ∧
      ∀ z ∈ readVisits u r T i O, z.1 ∈ Λ := by
  simp only [fitting,mem_ofPred_eq,readAncestor_eq (p:=O) ho,markedEdge,descendants,and_assoc]

lemma fitTotal_bounds (ho : good O.1.1) (hf : (descendants u r T O).Finite)
    (hd : OrdConnected (descendants u r T O)) (m : ℕ) (Λ : Finset ℤ) :
    fitTotal u r T m Λ O ∈ Icc (0:ℝ) (m:ℝ) := by
  rw [fitTotal_card]
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ?_⟩
  let L := Λ.filter (fun i => O ∈ fitting u r T m Λ i)
  have he : (L : Set ℤ) ⊆ markedEdge (descendants u r T O) m := fun i hi =>
    ((fitting_spec ho _ _ _ _ _ _).mp (Finset.mem_filter.mp hi).2).1
  have h := Set.ncard_le_ncard he (hf.subset fun _ h => h.1)
  rw [Set.ncard_coe_finset,markedEdge_size hf hd] at h
  exact h.trans (min_le_right _ _)

end TetrominoDeposition.Cell
