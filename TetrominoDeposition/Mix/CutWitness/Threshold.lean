/-
Le Chen. The threshold of L:mix-witness. It depends on the constants of
the gradients, on the power C₀ of the horizon and on J alone.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix.CutWitness

/-- The gradients are used at the smallest integer above log^2(2+n). -/
def scaleW (n : ℕ) : ℕ := ⌈Real.log (2 + n) ^ 2⌉₊

/-- The two errors, for a large logarithm ell and a horizon T between exp(ell)-2 and exp(C₀ ell). -/
lemma errors_small {C c C₀ J ell T w : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h600 : 600 ≤ ell) (hlC : 164 * C ≤ ell) (hlJ : J ≤ ell) (hlc : 2 * C₀ + J + 1 ≤ c * ell)
    (hT : Real.exp ell - 2 ≤ T) (hT' : T ≤ Real.exp (C₀ * ell))
    (_h1 : 1 ≤ Real.exp (C₀ * ell)) (hw : ell ^ 2 ≤ w) :
    300 * (1 + T) * Real.exp (-3 * T) + C * (T + 1) * (32 * T + 9) * Real.exp (-c * w) ≤
      Real.exp (-(J * ell)) := by
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ell by linarith)
  have T0 : 0 ≤ T := by nlinarith
  have big : ell + 1 ≤ Real.exp ell := Real.add_one_le_exp ell
  have a : 300 * (1 + T) * Real.exp (-3 * T) ≤ Real.exp (-(J * ell)) / 2 := by
    have e1 : 1 + T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    have e2 : Real.exp T * Real.exp (-3 * T) =
        Real.exp (-(J * ell)) * Real.exp (-(2 * T - J * ell)) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(2 * T - J * ell)) ≤ Real.exp (-ell) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg (show 0 ≤ ell by linarith) (sub_nonneg.mpr hlJ)]
    have e4 : Real.exp (-ell) ≤ 1 / 600 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have p := Real.exp_pos (-(J * ell))
    calc _ ≤ 300 * Real.exp T * Real.exp (-3 * T) := by gcongr
      _ = 300 * (Real.exp (-(J * ell)) * Real.exp (-(2 * T - J * ell))) := by rw [mul_assoc,e2]
      _ ≤ 300 * (Real.exp (-(J * ell)) * (1 / 600)) := by gcongr; exact e3.trans e4
      _ = _ := by ring
  have b : C * (T + 1) * (32 * T + 9) * Real.exp (-c * w) ≤ Real.exp (-(J * ell)) / 2 := by
    have e1 : C * (T + 1) * (32 * T + 9) ≤
        C * (2 * Real.exp (C₀ * ell)) * (41 * Real.exp (C₀ * ell)) := by
      gcongr <;> linarith
    have e2 : Real.exp (-c * w) ≤ Real.exp (-(c * ell ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left hw hc.le]
    have e3 : Real.exp (C₀ * ell) * Real.exp (C₀ * ell) * Real.exp (-(c * ell ^ 2)) =
        Real.exp (-(J * ell)) * Real.exp (-(c * ell ^ 2 - (2 * C₀ + J) * ell)) := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-(c * ell ^ 2 - (2 * C₀ + J) * ell)) ≤ Real.exp (-ell) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_right hlc (show 0 ≤ ell by linarith)]
    have e5 : 164 * C * Real.exp (-ell) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith
    have p := Real.exp_pos (-(J * ell))
    calc _ ≤ C * (2 * Real.exp (C₀ * ell)) * (41 * Real.exp (C₀ * ell)) *
          Real.exp (-(c * ell ^ 2)) := by gcongr
      _ = 82 * C * (Real.exp (-(J * ell)) * Real.exp (-(c * ell ^ 2 - (2 * C₀ + J) * ell))) := by
        rw [← e3]; ring
      _ ≤ 82 * C * (Real.exp (-(J * ell)) * Real.exp (-ell)) := by gcongr
      _ = Real.exp (-(J * ell)) * (164 * C * Real.exp (-ell)) / 2 := by ring
      _ ≤ Real.exp (-(J * ell)) * 1 / 2 := by gcongr
      _ = _ := by ring
  linarith

/-- The threshold of L:mix-witness. -/
theorem threshold {C c C₀ J : ℝ} (hC : 0 < C) (hc : 0 < c) (hC₀ : 1 ≤ C₀) (hJ : 0 < J) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ T : ℝ, n ≤ T → T ≤ (n : ℝ) ^ C₀ →
      16 ≤ scaleW n ∧ 90 * (scaleW n : ℝ) ≤ Real.log (2 + n) ^ 3 ∧
        5 * Real.log (2 + n) ^ 3 + 5 ≤ Real.log (2 + n) ^ 4 ∧ 1 ≤ Real.log (2 + n) ∧
        300 * (1 + T) * Real.exp (-3 * T) +
          C * (T + 1) * (32 * T + 9) * Real.exp (-c * scaleW n) ≤ (n : ℝ) ^ (-J) := by
  let K := 600 + J + 164 * C + (2 * C₀ + J + 1) / c
  have hK : 0 < (2 * C₀ + J + 1) / c := by positivity
  refine ⟨⌈Real.exp K⌉₊,Nat.one_le_ceil_iff.mpr (Real.exp_pos _),fun n hn T hT hT' => ?_⟩
  have hnK : Real.exp K ≤ n := Nat.ceil_le.mp hn
  have n0 : (0 : ℝ) < n := (Real.exp_pos _).trans_le hnK
  set ell := Real.log (2 + n) with hl
  have ex : Real.exp ell = 2 + n := Real.exp_log (by linarith)
  have hKl : K ≤ ell := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have h600 : 600 ≤ ell := by have := mul_pos (show (0 : ℝ) < 164 by norm_num) hC; linarith
  have hlC : 164 * C ≤ ell := by linarith
  have hlJ : J ≤ ell := by have := mul_pos (show (0 : ℝ) < 164 by norm_num) hC; linarith
  have hlc : 2 * C₀ + J + 1 ≤ c * ell := by
    have h : (2 * C₀ + J + 1) / c ≤ ell := by
      have := mul_pos (show (0 : ℝ) < 164 by norm_num) hC
      linarith
    rw [div_le_iff₀ hc] at h
    linarith
  have w1 : ell ^ 2 ≤ scaleW n := Nat.le_ceil _
  have w2 : (scaleW n : ℝ) < ell ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have s2 : 600 * ell ≤ ell ^ 2 := by nlinarith
  have s3 : 600 * ell ^ 2 ≤ ell ^ 3 := by nlinarith [sq_nonneg ell]
  have s4 : 600 * ell ^ 3 ≤ ell ^ 4 := by
    have : 0 ≤ ell ^ 3 := by positivity
    nlinarith
  refine ⟨?_,by linarith,by linarith,by linarith,?_⟩
  · have : (16 : ℝ) ≤ scaleW n := by linarith
    exact_mod_cast this
  · have up : (n : ℝ) ^ C₀ ≤ Real.exp (C₀ * ell) := by
      rw [mul_comm,Real.exp_mul,ex]
      exact Real.rpow_le_rpow n0.le (by linarith) (by linarith)
    have low : Real.exp (-(J * ell)) ≤ (n : ℝ) ^ (-J) := by
      rw [show -(J * ell) = ell * -J by ring,Real.exp_mul,ex]
      exact Real.rpow_le_rpow_of_nonpos n0 (by linarith) (by linarith)
    refine (errors_small hC hc h600 hlC hlJ hlc (by rw [ex]; linarith) (hT'.trans up) ?_
      w1).trans low
    exact Real.one_le_exp (by positivity)

end TetrominoDeposition.Mix.CutWitness
