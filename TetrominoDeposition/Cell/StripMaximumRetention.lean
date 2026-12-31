/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMaximum

variable {A H R C m n L K : ℝ}

lemma cutoff (ha : 1 ≤ A) (hn : n = A^2000) (hm : n*A^(-(65:ℝ)) ≤ m) :
    A ≤ m := by
  have hp := zero_lt_one.trans_le ha
  rw [hn,Real.rpow_neg hp.le,Real.rpow_ofNat,← div_eq_mul_inv] at hm
  refine le_trans ?_ hm
  rw [le_div_iff₀ (by positivity : 0 < A^65),← pow_succ']
  exact pow_le_pow_right₀ ha (by norm_num)

lemma retention {d : ℕ} (hH : 1 ≤ H) (ha : 3 ≤ base H)
    (hK : K ≤ periodRatio H ^ 10)
    (hd : 2067 + 20000*(divisions H + 2) ≤ (d:ℝ)) :
    (2*K+1) * (base H)⁻¹ ^ d ≤ (base H)^(-(2065:ℝ)) := by
  let A := base H
  let e := 2000*(divisions H + 2)
  have he : 0 ≤ e := by unfold e divisions; linarith
  have ha' : 1 ≤ A := le_trans (by norm_num) ha
  have hp := zero_lt_one.trans_le ha'
  have hr : 1 ≤ A^e := Real.one_le_rpow ha' he
  have hs : 1 ≤ (A^e)^10 := one_le_pow₀ hr
  have hk : 2*K+1 ≤ A^(2:ℝ) * (A^e)^10 := by
    have h : 3 ≤ A^(2:ℝ) := ha.trans (by rw [Real.rpow_two]; exact le_self_pow₀ ha' (by decide))
    change K ≤ (A^e)^10 at hK
    exact le_trans (by linarith only [hK,hs] : 2*K+1 ≤ 3*(A^e)^10)
      (mul_le_mul_of_nonneg_right h (by positivity))
  change (2*K+1) * A⁻¹ ^ d ≤ A^(-(2065:ℝ))
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ A⁻¹ ^ d)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le,inv_pow,← Real.rpow_natCast,← Real.rpow_neg hp.le,
    ← Real.rpow_add hp,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le ha'
  unfold e
  push_cast
  linarith only [hd]

end StripMaximum

end TetrominoDeposition.Cell
