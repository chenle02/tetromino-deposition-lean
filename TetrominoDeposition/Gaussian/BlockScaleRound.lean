/-
Le Chen. Rounding the length and number of increments in one block. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.BlockTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Gaussian

/-- The rounding error costs at most one power of the smoothing parameter
on each side, once that parameter is at most one half. -/
lemma block_scale_round {n β τ : ℝ} (hn : 1 ≤ n) (hb : β < 1/4)
    (he : τ = n ^ (-β/300)) (ht : τ ≤ 1/2) :
    let l := ⌊n ^ (1-β) + 1/2⌋₊
    let h := (l : ℝ) / n
    1 ≤ l ∧ τ ^ (301 : ℝ) ≤ h ∧ h ≤ τ ^ (299 : ℝ) := by
  intro l h
  have hn' := zero_lt_one.trans_le hn
  have ht' : 0 < τ := by
    rw [he]
    exact Real.rpow_pos_of_pos hn' _
  have hy : 1 ≤ n ^ (1-β) := Real.one_le_rpow hn (by linarith only [hb])
  have h₁ : 1 ≤ l := (Nat.one_le_floor_iff _).mpr (by linarith only [hy])
  have hl : n ^ (1-β)/2 ≤ (l : ℝ) := by
    have hlt : n ^ (1-β) + 1/2 < (l : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hy, hlt]
  have hu : (l : ℝ) ≤ 2 * n ^ (1-β) := by
    have hle : (l : ℝ) ≤ n ^ (1-β) + 1/2 := Nat.floor_le (by positivity)
    linarith only [hy, hle]
  have hpow : τ ^ (300 : ℝ) = n ^ (1-β) / n := by
    rw [he, ← Real.rpow_mul hn'.le, ← Real.rpow_sub_one hn'.ne']
    congr 1
    ring
  refine ⟨h₁, ?_, ?_⟩
  · rw [show (301 : ℝ) = 300 + 1 by norm_num, Real.rpow_add_one ht'.ne', hpow]
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ n ^ (1-β) / n)).trans ?_
    rw [div_mul_eq_mul_div, mul_one_div]
    exact div_le_div_of_nonneg_right hl hn'.le
  · apply le_of_mul_le_mul_right _ ht'
    rw [← Real.rpow_add_one ht'.ne', show (299 : ℝ) + 1 = 300 by norm_num, hpow]
    refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ h by unfold h; positivity)).trans ?_
    unfold h
    rw [div_mul_eq_mul_div, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith only [hu]) hn'.le

/-- Both estimates concern the same rounded number of increments. -/
lemma block_scale_ceil {h τ : ℝ} (hh : 0 < h) (ht : 0 < τ) (hu : τ ≤ 1/2)
    (hb : h ≤ τ ^ (299 : ℝ)) :
    let m := ⌈h ^ (-(1:ℝ)/2)⌉₊
    1 ≤ m ∧ Real.sqrt (m*h) ≤ τ^3 ∧ (m:ℝ)^(-(1:ℝ)/28) ≤ τ^4 := by
  intro m
  have ht₁ : τ ≤ 1 := by linarith only [hu]
  have hh₁ : h ≤ 1 := hb.trans (Real.rpow_le_one ht.le ht₁ (by norm_num))
  have hp := Real.rpow_pos_of_pos hh (-(1:ℝ)/2)
  refine ⟨Nat.one_le_ceil_iff.mpr hp, ?_, ?_⟩
  · have h₁ : 1 ≤ h ^ (-(1:ℝ)/2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh₁ (by norm_num)
    have hm : (m : ℝ) ≤ 2 * h ^ (-(1:ℝ)/2) := by
      have hlt : (m : ℝ) < h ^ (-(1:ℝ)/2) + 1 := Nat.ceil_lt_add_one hp.le
      linarith only [h₁, hlt]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (mul_le_mul_of_nonneg_right hm hh.le).trans ?_⟩
    rw [mul_assoc, ← Real.rpow_add_one hh.ne', show -(1:ℝ)/2 + 1 = 1/2 by norm_num]
    have hs : h ^ ((1:ℝ)/2) ≤ τ ^ 7 := by
      refine (Real.rpow_le_rpow hh.le hb (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
      rw [← Real.rpow_mul ht.le, ← Real.rpow_ofNat τ 7]
      exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)
    refine (mul_le_mul_of_nonneg_left hs zero_le_two).trans ?_
    rw [← pow_mul, show 3 * 2 = 6 by decide, pow_succ τ 6, mul_left_comm]
    exact mul_le_of_le_one_right (pow_nonneg ht.le _) (by linarith only [hu])
  · have hm : h ^ (-(1:ℝ)/2) ≤ (m : ℝ) := Nat.le_ceil _
    refine (Real.rpow_le_rpow_of_nonpos hp hm (by norm_num : -(1:ℝ)/28 ≤ 0)).trans ?_
    rw [← Real.rpow_mul hh.le]
    refine (Real.rpow_le_rpow hh.le hb (by norm_num : (0:ℝ) ≤ -1/2 * (-1/28))).trans ?_
    rw [← Real.rpow_mul ht.le, ← Real.rpow_ofNat τ 4]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num)

end TetrominoDeposition.Gaussian
