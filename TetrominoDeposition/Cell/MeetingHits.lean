/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MeetingTests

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

def eventUnit (e : Prop) : ℝ := if e then 1 else 0

lemma eventUnit_bounds (e : Prop) : eventUnit e ∈ Icc (0:ℝ) 1 := by
  unfold eventUnit
  split <;> simp

lemma eventUnit_meas {q : Ω → Prop} (h : MeasurableSet {ω | q ω}) :
    Measurable (fun ω => eventUnit (q ω)) :=
  Measurable.ite h measurable_const measurable_const

lemma eventUnit_int {q : Ω → Prop} (h : MeasurableSet {ω | q ω}) :
    Integrable (fun ω => eventUnit (q ω)) P := by
  refine (integrable_const (1:ℝ)).mono' (eventUnit_meas h).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (eventUnit_bounds _).1]
  exact (eventUnit_bounds _).2

omit [IsProbabilityMeasure P] in
lemma eventUnit_mean {q : Ω → Prop} (h : MeasurableSet {ω | q ω}) :
    (∫ ω, eventUnit (q ω) ∂P) = P.real {ω | q ω} := by
  rw [← integral_indicator_one h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp [indicator,eventUnit])

def markedCost (u : ℝ) (r T : Time) (Λ : Finset ℤ) (E : ℤ → Set ParentHistory)
    (p : ParentHistory) : ℝ :=
  ∑ i ∈ Λ, eventUnit (readAncestor u r T p i = 0 ∧ p ∈ E i)

lemma markedCost_meas (u : ℝ) (r T : Time) (Λ : Finset ℤ)
    (he : ∀ i, MeasurableSet (E i)) : Measurable (markedCost u r T Λ E) :=
  Finset.measurable_fun_sum Λ fun i _ => eventUnit_meas
    ((measurableSet_eq_fun (readAncestor_meas u r T).eval measurable_const).inter (he i))

lemma markedCost_bounds (u : ℝ) (r T : Time) (Λ : Finset ℤ)
    (E : ℤ → Set ParentHistory) (p : ParentHistory) :
    0 ≤ markedCost u r T Λ E p ∧ markedCost u r T Λ E p ≤ (Λ.card:ℝ) := by
  refine ⟨Finset.sum_nonneg fun _ _ => (eventUnit_bounds _).1,?_⟩
  exact (Finset.sum_le_sum (s:=Λ) fun i _ => (eventUnit_bounds
    (readAncestor u r T p i = 0 ∧ p ∈ E i)).2).trans_eq (by simp)

end TetrominoDeposition.Cell
