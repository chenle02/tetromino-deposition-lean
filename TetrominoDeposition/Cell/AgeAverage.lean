/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.BondDrift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

lemma age_sum (h : Inputs (cellLaw α) P N M) (t : Time) (k : ℕ) :
    let m := plainMean P N M
    k * (Real.exp (-1) * (α:ℝ) * sigma P N M t) ≤
      2 * (m (k+t) - m t + m k - m 0) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    have he := (abs_le.mp (sigma_diff h k t)).1
    have hpos := mul_le_mul_of_nonneg_left he
      (show 0 ≤ Real.exp (-1) * (α:ℝ) from mul_nonneg (Real.exp_pos _).le α.property.1)
    rw [Nat.cast_succ,Nat.cast_succ,add_right_comm (k:Time) 1 t]
    linarith [bond_drift h (k+t),bond_drift h k]

omit [IsProbabilityMeasure μ] in
lemma plain_bounds (h : Inputs μ P N M) (t : Time) :
    0 ≤ plainMean P N M t ∧ plainMean P N M t ≤ 96 * Real.exp 1 * t := by
  simpa only [plainMean,scoreFromZero,initialWindow,abs_zero,add_zero,mul_one,
    NNReal.coe_zero,sub_zero] using (lineScore_mean h 0 (initialWindow t) .output 0).2

lemma sigma_bound (h : Inputs (cellLaw α) P N M) (hα : 0 < (α:ℝ)) (t : Time) :
    sigma P N M t ≤ bondCost α := by
  have he := Real.exp_pos 1
  have hb : Real.exp (-1) * (α:ℝ) * sigma P N M t ≤ 384 * Real.exp 1 := by
    by_contra! hx
    obtain ⟨k,hk⟩ := exists_nat_gt (192 * Real.exp 1 * t /
      (Real.exp (-1) * (α:ℝ) * sigma P N M t - 384 * Real.exp 1))
    have hg := (div_lt_iff₀ (sub_pos.mpr hx)).mp hk
    have h₁ := (plain_bounds h (k+t)).2
    have h₂ := (plain_bounds h k).2
    rw [NNReal.coe_add,NNReal.coe_natCast] at h₁
    rw [NNReal.coe_natCast] at h₂
    linarith only [hg,h₁,h₂,(plain_bounds h t).1,(plain_bounds h 0).1,age_sum h t k]
  rw [Real.exp_neg,inv_mul_eq_div,div_mul_eq_mul_div,(div_le_iff₀ he)] at hb
  rw [bondCost,le_div_iff₀ hα]
  linarith

end TetrominoDeposition.Cell
