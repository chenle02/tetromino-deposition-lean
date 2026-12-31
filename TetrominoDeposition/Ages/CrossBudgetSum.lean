/-
Le Chen. Summing restart costs over all signed box changes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CrossBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

def crossSum (k : ℝ) : ℝ := ∑' j : ℤ, Real.exp (-(k * |(j:ℝ)|) / 2)

variable {k a z M C : ℝ} {S : ℤ → ℝ}

lemma cross_summable (hk : 0 < k) :
    Summable (fun j : ℤ => Real.exp (-(k * |(j:ℝ)|) / 2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-(k * n) / 2)) := by
    refine (Real.summable_exp_nat_mul_iff.mpr (show -k/2 < 0 by linarith)).congr ?_
    intro n
    congr 1
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using And.intro h h

lemma crossSum_pos (hk : 0 < k) : 0 < crossSum k :=
  (cross_summable hk).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

lemma crossSum_one_le (hC : ∀ J : Finset ℤ, (∑ j ∈ J, Real.exp (-|(j:ℝ)| / 2)) ≤ C) :
    crossSum 1 ≤ C := by
  simpa only [crossSum, one_mul] using shiftBox_summable.tsum_le_of_sum_le hC

/-- Separate the displacement weight from the common exponential factor. -/
lemma cross_series_rate (hk : 0 < k) (hM : 0 ≤ M) (hC : crossSum k ≤ C)
    (hS : ∀ j, 0 ≤ S j)
    (hb : ∀ j, S j ≤ M * Real.exp (-(k * (z-a + |(j:ℝ)| / 2)))) :
    Summable S ∧ (∑' j, S j) ≤ M * Real.exp (-(k*z)) * Real.exp (k*a) * C := by
  let B := M * Real.exp (-(k*z)) * Real.exp (k*a)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
  have h (j : ℤ) : S j ≤ B * Real.exp (-(k * |(j:ℝ)|) / 2) := by
    apply (hb j).trans_eq
    unfold B
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hs := (cross_summable hk).mul_left B
  have ht := Summable.of_nonneg_of_le hS h hs
  refine ⟨ht, (ht.tsum_le_tsum h hs).trans ?_⟩
  rw [(cross_summable hk).tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hC hB

lemma cross_series_shift (hM : 0 ≤ M) (hS : ∀ j, 0 ≤ S j)
    (hb : ∀ j, S j ≤ M * Real.exp (-(z-a + |(j:ℝ)| / 2))) :
    Summable S ∧ (∑' j, S j) ≤ M * Real.exp (-z) * Real.exp a * crossSum 1 := by
  simpa only [one_mul] using
    cross_series_rate (a := a) (z := z) zero_lt_one hM le_rfl hS (by simpa only [one_mul] using hb)

lemma cross_series (hM : 0 ≤ M) (hS : ∀ j, 0 ≤ S j)
    (hb : ∀ j, S j ≤ M * Real.exp (-(z-7 + |(j:ℝ)| / 2))) :
    Summable S ∧ (∑' j, S j) ≤ M * Real.exp (-z) * Real.exp 7 * crossSum 1 :=
  cross_series_shift hM hS hb

end TetrominoDeposition.Ages.Diagram
