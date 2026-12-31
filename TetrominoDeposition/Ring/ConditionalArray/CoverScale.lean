/-
Le Chen. The dyadic level shift that pays for a full spatial cover. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.JoinThree

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

/-- Compare the height scale of one interval to the matched scale.
Shifting the level by i multiplies the threshold by 4^i and pays
for at most 96·16^i spatial intervals. -/
lemma cover_scale {w A : ℝ} (hw : 0 < w) (ha : w ≤ A) :
    ∃ i : ℕ, w * 4^i ≤ A ∧ A^2 ≤ 2^(4*(i+1)) * w^2 ∧
      (binCount 1 (4*(i+1)) : ℝ) ≤ 96 * 16^i := by
  obtain ⟨i,hl,hu⟩ := exists_nat_pow_near ((one_le_div hw).mpr ha) (by norm_num : (1:ℝ) < 4)
  refine ⟨i,by rw [mul_comm]; exact (le_div_iff₀ hw).mp hl,?_,?_⟩
  · have hh := pow_le_pow_left₀ (hw.le.trans ha) ((div_lt_iff₀ hw).mp hu).le 2
    rwa [mul_pow,← pow_mul,mul_comm (i+1),pow_mul,show (4:ℝ)^2 = 2^4 by norm_num,
      ← pow_mul] at hh
  · refine (binCount_le le_rfl _).trans_eq ?_
    rw [pow_mul,show (2:ℝ)^4 = 16 by norm_num,pow_succ]
    ring

lemma cover_payment {r : ℝ} (hr : Real.log 16 ≤ r) (j i : ℕ) :
    16^i * Real.exp (-(r*((j+i : ℕ):ℝ))) ≤ Real.exp (-(r*j)) := by
  rw [← Real.exp_log (by positivity : (0:ℝ) < 16^i),Real.log_pow,← Real.exp_add,
    Real.exp_le_exp,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg i)]

end TetrominoDeposition.Ring.Passages
