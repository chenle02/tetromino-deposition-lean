/-
Le Chen. Summing squared displacements with one common curvature. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MeanBudget
public import TetrominoDeposition.Gaussian.MixedAnchor
public import TetrominoDeposition.Gaussian.Soft

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {n l m : ℕ} {τ A : ℝ} {D : ℝ≥0}

def blockMean (l m : ℕ) (X : Profile ℝ) :=
  (∑ j ∈ Finset.range m, increment l 0 j X ^ 2) / (m:ℝ)

lemma jump_square (n : ℕ) (hl : 1 ≤ l) (j : ℕ) (X : Profile ℝ) :
    jumpAt n l ((j*l:ℕ):ℤ) X ^ 2 = (l/(n:ℝ)) * increment l 0 j X ^ 2 := by
  have h : (0:ℝ) < l := Nat.cast_pos.mpr hl
  simp only [jumpAt,increment,Nat.cast_mul,zero_add,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [div_mul_div_comm, mul_comm (l:ℝ), mul_div_mul_right _ _ h.ne']

lemma quadratic_sum (n : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (b : ℝ) (X : Profile ℝ) :
    (∑ j ∈ Finset.range m, b * jumpAt n l ((j*l:ℕ):ℤ) X ^ 2 / 2) =
      b * ((m:ℝ) * (l/(n:ℝ)) * blockMean l m X) / 2 := by
  have h : (0:ℝ) < m := Nat.cast_pos.mpr hm
  simp only [jump_square n hl,← Finset.sum_div,← Finset.mul_sum]
  unfold blockMean
  rw [mul_comm (m:ℝ) (_/_),mul_assoc (_/_) (m:ℝ),mul_div_cancel₀ _ h.ne']

lemma bend_deviation (ht : 0 < τ) (ha : 0 < A) (c d r : ℝ) (hr : 0 ≤ r) :
    |bend τ A c * (r * d) / 2 - bend τ A c * (r * D) / 2| ≤
      (1 + (d-D)^2 / τ^4) * (r * τ) := by
  have hdev : |d - D| ≤ (1+(d-D)^2/τ^4) * τ^2 := by
    have hq := sq_nonneg (|d-(D:ℝ)| - τ^2)
    rw [sub_sq,sq_abs] at hq
    field_simp
    nlinarith only [hq,sq_nonneg (d-(D:ℝ)),sq_nonneg (τ^2)]
  rw [show bend τ A c * (r * d) / 2 - bend τ A c * (r * D) / 2 =
    bend τ A c * (d - D) * r / 2 by ring,abs_div,abs_mul,abs_mul,
    abs_of_nonneg hr,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hq := mul_le_mul (bend_bounds ht ha c) hdev (abs_nonneg _) (by positivity)
  have hb := mul_le_mul_of_nonneg_right hq hr
  rw [show 1 / τ * ((1 + (d - D)^2 / τ^4) * τ^2) * r =
    (1 + (d - D)^2 / τ^4) * (r * τ) by field_simp] at hb
  exact le_trans (half_le_self (by positivity)) hb

end TetrominoDeposition.Gaussian
