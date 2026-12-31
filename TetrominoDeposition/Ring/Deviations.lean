/-
Le Chen. One-sided squared deviations of any monotone sequence. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.ComparisonTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

def above (x : ℝ) := (max x 0)^2

lemma above_le (x : ℝ) : above x ≤ x^2 := by
  unfold above
  rcases le_total x 0 with h|h
  · simpa only [max_eq_right h,zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg x
  · rw [max_eq_left h]

lemma above_add (x : ℝ) : above x + above (-x) = x^2 := by
  unfold above
  rcases le_total 0 x with h|h
  · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]

lemma above_mono : Monotone above :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2

def flag (D : Set ℕ) := D.indicator (1 : ℕ → ℝ)

lemma flag_le (D : Set ℕ) (n : ℕ) : 0 ≤ flag D n ∧ flag D n ≤ 1 := by
  by_cases h : n ∈ D <;> simp [flag,h]

lemma compare_square {x : ℕ → ℝ} (hm : Monotone x) (n k : ℕ) (b : ℝ) :
    flag (Ici n) k * above (x n - b) + flag (Iic n) k * above (-(x n - b)) ≤
      (x k - b)^2 := by
  rcases lt_trichotomy n k with h|rfl|h
  · simp only [flag,indicator_of_mem (show k ∈ Ici n from h.le),
      indicator_of_notMem (show k ∉ Iic n from not_le.mpr h),Pi.one_apply,
      one_mul,zero_mul,add_zero]
    exact (above_mono (sub_le_sub (hm h.le) le_rfl)).trans (above_le _)
  · simp [flag, -neg_sub, above_add]
  · simp only [flag,indicator_of_notMem (show k ∉ Ici n from not_le.mpr h),
      indicator_of_mem (show k ∈ Iic n from h.le),Pi.one_apply,
      one_mul,zero_mul,zero_add]
    exact (above_mono (neg_le_neg (sub_le_sub (hm h.le) le_rfl))).trans
      ((above_le _).trans_eq (neg_sq _))

end TetrominoDeposition.Ring
