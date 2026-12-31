module

public import TetrominoDeposition.Cell.UpStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

variable (g : Bins ι) [Fintype ι]

/-- Track a nonnegative factor for the total mass along the chain.
This avoids dividing by the probability of a count vector. -/
lemma Bins.up_factor (h : MarkedClocks α P N B) (hm : MeasurableSet D)
    (hd : MonotoneByInsertion P α (clocksOf N B) true D)
    (n m : ι → ℕ) (hnm : n ≤ m) :
    let X := clocksOf N B
    ∃ r : ℝ, 0 ≤ r ∧ g.massReal P X univ m = r * g.massReal P X univ n ∧
      r * g.massReal P X D n ≤ g.massReal P X D m := by
  classical
  let X := clocksOf N B
  induction m using WellFounded.induction
    (measure (fun k : ι → ℕ => ∑ j, k j)).wf with
  | h m ih =>
  by_cases e : m ≤ n
  · rw [le_antisymm e hnm]
    exact ⟨1,zero_le_one, by simp, by simp⟩
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ j, m j ≤ n j from e)
  let k := fun j => m j - if i = j then 1 else 0
  have hk : n ≤ k := by
    intro j
    by_cases hj : i = j
    · subst j
      simp only [k,ite_true]
      omega
    · simpa [k,hj] using hnm j
  have hsum : ∑ j, k j < ∑ j, m j := by
    refine Finset.sum_lt_sum (fun j _ => Nat.sub_le _ _) ⟨i, Finset.mem_univ _, ?_⟩
    simp only [k,ite_true]
    omega
  obtain ⟨r,hr,he,hd'⟩ := ih k hsum hk
  have eq : m = bump k i := by
    funext j
    by_cases hj : i = j
    · subst j
      simp only [k,bump,ite_true]
      omega
    · simp [bump,k,hj]
  let v := (intensity α (g.tag i).2:ℝ) * ((g.hi i:ℝ) - (g.lo i:ℝ))
  have hv : 0 ≤ v := mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr
    (NNReal.coe_le_coe.mpr (g.le i)))
  have ht : (0:ℝ) < k i + 1 := by positivity
  refine ⟨v / (k i + 1) * r, by positivity, ?_, ?_⟩
  · rw [eq, mul_assoc, ← he, div_mul_eq_mul_div, eq_div_iff ht.ne', mul_comm]
    exact g.uniform h k i
  · rw [eq, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ ht, mul_comm (g.massReal _ _ _ _)]
    exact (mul_le_mul_of_nonneg_left hd' hv).trans (g.up_step h hm hd k i)

theorem atomOrder (h : MarkedClocks α P N B) : AtomOrder P α (clocksOf N B) := by
  intro D hm hd ι _ g n m hnm
  obtain ⟨r,_,he,hd'⟩ := g.up_factor h hm hd n m hnm
  rw [← g.total m, ← g.total n, he, mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd' (g.nonneg _ _)

end TetrominoDeposition.Cell
