/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.FittingLimit
public import TetrominoDeposition.Cell.RecentLaunch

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

/-- The clock stop is deliberately absent here. -/
def winningEdge (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) : Set RepeatInput :=
  {p | p.1.1 ∈ fitting u r T m Λ i ∧ p.1.1 ∉ noRecent r T i ∧
    b < (repeatValue u r T i p : ℝ)}

def winningTotal (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (p : RepeatInput) : ℝ :=
  min (m:ℝ) (∑ i ∈ Λ, eventUnit (p ∈ winningEdge u r T b m Λ i))

lemma winningEdge_meas (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    MeasurableSet (winningEdge u r T b m Λ i) :=
  ((fitting_meas u r T m Λ i).preimage measurable_fst.fst).inter
    (((noRecent_meas r T i).compl.preimage measurable_fst.fst).inter
      (measurableSet_lt measurable_const ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (repeatValue_meas u r T i))))

lemma winningTotal_meas (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    Measurable (winningTotal u r T b m Λ) :=
  measurable_const.min (Finset.measurable_fun_sum _ fun _ _ =>
    eventUnit_meas (winningEdge_meas _ _ _ _ _ _ _))

lemma winningTotal_int {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {f : S → RepeatInput} (hf : Measurable f) (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ)
    (Λ : Finset ℤ) :
    Integrable (fun z => winningTotal u r T b m Λ (f z)) Q := by
  refine Integrable.of_bound ((winningTotal_meas _ _ _ _ _ _).comp hf).aestronglyMeasurable m ?_
  filter_upwards with z
  have he : 0 ≤ winningTotal u r T b m Λ (f z) :=
    le_min (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => (eventUnit_bounds _).1)
  rw [Real.norm_eq_abs,abs_of_nonneg he]
  exact min_le_left _ _

lemma winningTotal_eq {p : RepeatInput} (hf : fitTotal u r T m Λ p.1.1 ≤ (m:ℝ)) (b : ℝ) :
    winningTotal u r T b m Λ p = ∑ i ∈ Λ, eventUnit (p ∈ winningEdge u r T b m Λ i) := by
  refine min_eq_right (le_trans (Finset.sum_le_sum ?_) hf)
  intro i _
  by_cases h : p ∈ winningEdge u r T b m Λ i
  · simp [eventUnit,h,h.1]
  rw [show eventUnit (p ∈ winningEdge u r T b m Λ i) = 0 from ite_eq_right h]
  exact (eventUnit_bounds _).1

end TetrominoDeposition.Cell
