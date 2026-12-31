/-
Le Chen. Counting marked lists with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripLists

lemma binomial (n m : ℕ) (hm : 0 < m) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * n / m)^m := by
  have h := Real.pow_div_factorial_le_exp (m:ℝ) (Nat.cast_nonneg _) m
  have he : Real.exp m = (Real.exp 1)^m := by rw [← Real.exp_natCast_mul,mul_one]
  rw [he] at h
  have h₀ : 0 < (m:ℝ)^m := by positivity
  refine (Nat.choose_le_pow_div m n).trans ?_
  rw [div_pow,mul_pow,le_div_iff₀ h₀]
  calc
    _ = ((m:ℝ)^m / m.factorial) * (n:ℝ)^m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

lemma list_rate {n m K L : ℕ} {p : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    (↑(n.choose m * (2*K+1) * (2*L+m).choose m) : ℝ) * p^m ≤
      (2*(K:ℝ)+1) * (Real.exp 2 * n * (2*(L:ℝ)+m) * p / (m:ℝ)^2)^m := by
  have h := binomial (2*L+m) m hm
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (binomial n m hm) (show 0 ≤ 2*(K:ℝ)+1 by positivity))
    h (Nat.cast_nonneg _) (by positivity)) (pow_nonneg hp m)
  refine h'.trans_eq ?_
  rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
  simp only [div_pow,mul_pow,← pow_mul]
  ring

end StripLists

end TetrominoDeposition.Cell
