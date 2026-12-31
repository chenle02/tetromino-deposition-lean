/-
Le Chen. Restriction of retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRestrictTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripRestrict

variable {B S R C π : ℝ} {ι : Type} {J : Finset ι} {f : ι → ℝ}

/-- Pay for at most 3R¹² retained pairs with one shift of the exponent. -/
lemma retained_sum (hR : 1 ≤ R) (hj : (J.card:ℝ) ≤ 3*R^12)
    {a b T : ℝ} (ht : 0 ≤ T) (he : (12:ℝ) + a = b)
    (hf : ∀ i ∈ J, f i ≤ T * R^a) :
    ∑ i ∈ J, f i ≤ 3*T*R^b := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ ∑ _i ∈ J, T * R^a := Finset.sum_le_sum hf
    _ = (J.card:ℝ) * (T * R^a) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 3*R^12 * (T * R^a) := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = _ := by
      rw [← he,Real.rpow_add hr,Real.rpow_ofNat]
      ring

lemma range_rate (hR : 1 ≤ R) (hp : 0 ≤ π) {x y : ℝ}
    (hx : x ≤ C*R^(-(10000:ℝ))*π) (hy : y ≤ R^(-(12000:ℝ))*π) :
    x+y ≤ (C+1)*R^(-(10000:ℝ))*π := by
  have h : R^(-(12000:ℝ)) ≤ R^(-(10000:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  exact (add_le_add hx (hy.trans (mul_le_mul_of_nonneg_right h hp))).trans_eq (by ring)

end StripRestrict

end TetrominoDeposition.Cell
