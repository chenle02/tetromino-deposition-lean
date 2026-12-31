/-
Le Chen. The union bound on all tested levels of the time grid. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Growth
public import TetrominoDeposition.Ring.ConditionalBox.CellTest
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box Lift

lemma choose_tail {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ U : ℝ, 1 ≤ U ∧ 2 * C * Real.exp (-U) ≤ ε := by
  let z := ε / (2 * C)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨max 1 (-Real.log z),le_max_left _ _,?_⟩
  rw [mul_comm (2 * C),← le_div_iff₀ (by positivity)]
  exact (Real.exp_le_exp.mpr (neg_le.mp (le_max_right _ _))).trans_eq
    (Real.exp_log hz)

lemma level_cost (C U : ℝ) (j : ℕ) :
    (2 : ℝ)^j * (C * Real.exp (-(parameter U j))) =
      C * Real.exp (-U) * (1/(2:ℝ))^j := by
  have h : (2 : ℝ)^j ≠ 0 := by positivity
  rw [parameter,neg_add,Real.exp_add,Real.exp_neg (2 * _),two_mul,
    Real.exp_add,Real.exp_log (by positivity),one_div,inv_pow]
  field_simp

/-- Only levels m through k have to succeed. The probability estimate
is uniform in the number of those levels. -/
lemma failure_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {C U : ℝ} (hC : 1 ≤ C) (m k : ℕ) (f : ℕ → ℕ → Ω → Prop) (H : Set Ω)
    (hs : ∀ᵐ ω ∂P, (∀ j, m ≤ j → j ≤ k → ∀ i < 2^j, f j i ω) → ω ∈ H)
    (h : ∀ j, m ≤ j → j ≤ k → ∀ i < 2^j,
      P.real {ω | ¬ f j i ω} ≤ C * Real.exp (-(parameter U j))) :
    P.real Hᶜ ≤ 2 * C * Real.exp (-U) := by
  let F := fun j => ⋃ i ∈ Finset.range (2^j), {ω | m ≤ j ∧ ¬ f j i ω}
  have sub : P.real Hᶜ ≤ P.real (⋃ j ∈ Finset.range (k+1), F j) := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hs] with ω hω
    intro bad
    by_contra none
    apply bad
    apply hω
    intro j hj hj' i hi
    exact of_not_not fun hn => none (mem_iUnion₂.mpr
      ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj'),
        mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi,hj,hn⟩⟩)
  have per (j) (hj : j ∈ Finset.range (k+1)) :
      P.real (F j) ≤ C * Real.exp (-U) * (1/(2:ℝ))^j := by
    rw [← level_cost,← show ((2^j : ℕ) : ℝ) = 2^j by simp]
    refine union_range_bound _ _ _ ?_
    intro i hi
    by_cases hm : m ≤ j
    · simp only [hm,true_and]
      exact h j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i hi
    · simp only [hm,false_and,Set.ofPred_false,measureReal_empty]
      positivity
  refine sub.trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum per).trans ?_))
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le (k+1))
    (show 0 ≤ C * Real.exp (-U) by positivity)).trans_eq (by ring)

end TetrominoDeposition.Ring.Returns
