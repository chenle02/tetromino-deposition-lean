/-
Le Chen. Iterate a uniform exponential moment through deterministic cuts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChoiceExpCentre
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma box_exp_sum {f : ℕ → Ω → ℝ} {d : ℝ} {n : ℕ}
    (hi : ∀ j < n, Integrable (fun ω => Real.exp (f j ω)) P ∧
      (∫ ω, Real.exp (f j ω) ∂P) ≤ Real.exp (-d))
    (hh : ∀ j < n, IndepFun (fun ω => Real.exp (∑ i ∈ Finset.range j, f i ω))
      (fun ω => Real.exp (f j ω)) P) :
    P.real {ω | 0 ≤ ∑ i ∈ Finset.range n, f i ω} ≤ Real.exp (-d*n) := by
  let S (j : ℕ) (ω : Ω) := Real.exp (∑ i ∈ Finset.range j, f i ω)
  have hs (j : ℕ) (hj : j ≤ n) :
      Integrable (S j) P ∧ (∫ ω, S j ω ∂P) ≤ Real.exp (-d*j) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      obtain ⟨hI,hE⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨hF,hB⟩ := hi j hj
      have hind := hh j hj
      have he : S (j+1) = fun ω => S j ω * Real.exp (f j ω) := by
        funext ω
        simp only [S,Finset.sum_range_succ,Real.exp_add]
      rw [he]
      refine ⟨hind.integrable_mul hI hF,?_⟩
      refine (hind.integral_fun_mul_eq_mul_integral hI.aestronglyMeasurable
        hF.aestronglyMeasurable).trans_le ?_
      refine (mul_le_mul hE hB (integral_nonneg fun _ => (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,Nat.cast_succ,mul_add,mul_one]
  obtain ⟨hI,hE⟩ := hs n le_rfl
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hI 1
  simp only [one_mul,Real.one_le_exp_iff] at ht
  exact ht.trans hE

end TetrominoDeposition.Ages.Diagram
