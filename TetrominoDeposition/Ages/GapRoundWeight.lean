/-
Le Chen. Exponential weights for the changes of box index. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ShiftBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

lemma gap_round_weight {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ S : Finset ℤ,
      (∑ j ∈ S, Real.exp (-L * |(j:ℝ)|)) ≤ Real.exp (c/2) := by
  obtain ⟨C,hC,hs⟩ := shiftBox_exp_bound
  let A := C/(c/2)
  have hA : 0 < A := div_pos hC (half_pos hc)
  have hb : Real.exp (-A) * C ≤ c/2 := by
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀' (half_pos hc)).mp
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp A))
  refine ⟨A+1/2,by positivity,fun S => ?_⟩
  have h (j : ℤ) : Real.exp (-(A+1/2) * |(j:ℝ)|) ≤
      (if j = 0 then 1 else 0) + Real.exp (-A) * Real.exp (-|(j:ℝ)| / 2) := by
    by_cases hj : j = 0
    · subst j
      simp only [Int.cast_zero,abs_zero,mul_zero,Real.exp_zero,ite_true]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right hj,zero_add,← Real.exp_add]
    have hj' : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact Real.exp_le_exp.mpr (by linarith only [le_mul_of_one_le_right hA.le hj'])
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq']
  have hi : (if (0:ℤ) ∈ S then 1 else 0 : ℝ) ≤ 1 := by split <;> norm_num
  have ht := (mul_le_mul_of_nonneg_left (hs S) (Real.exp_pos (-A)).le).trans hb
  exact (add_le_add hi ht).trans ((add_comm _ _).le.trans (Real.add_one_le_exp _))

end TetrominoDeposition.Ages.Diagram
