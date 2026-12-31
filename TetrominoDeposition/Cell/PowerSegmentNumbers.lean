/-
Le Chen. L:power-segment, numbers (Chapter 15): the case of a small ε² r, the exponent of the
straight scores, the sum over the radii and the absorption of a negative power of the
tolerance.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

namespace Traced

lemma exp_neg_le_pow {x : ℝ} (hx : 0 < x) (M : ℕ) :
    Real.exp (-x) ≤ M.factorial / x^M := by
  have h := Real.pow_div_factorial_le_exp x hx.le M
  have hp : 0 < x^M / M.factorial := by positivity
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ hp h

/-- When the bias of the mean is not absorbed, ε⁴ r is bounded. -/
lemma bias_small {K ε r : ℝ} (hK : 0 < K) (hε : 0 < ε) (hr : 1 ≤ r)
    (h : ¬ K * Real.sqrt ((1 + r) * Real.log (2 + r)) ≤ ε * r / 2) :
    ε^4 * r < 1024 * K^4 := by
  rw [not_le] at h
  have r0 : 0 < r := by linarith
  set s := Real.sqrt r with hsdef
  have hs : s * s = r := Real.mul_self_sqrt r0.le
  have s0 : 0 < s := Real.sqrt_pos.2 r0
  have hlog0 : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 + r) ≤ 4 * s := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < 2 + r))
    rw [Real.log_sqrt (by linarith)] at h1
    have h2 : Real.sqrt (2 + r) ≤ 2 * s :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith
  have hX : 0 ≤ (1 + r) * Real.log (2 + r) := by positivity
  have hX' : (1 + r) * Real.log (2 + r) ≤ 8 * r * s := by
    have : (1 + r) * Real.log (2 + r) ≤ (2 * r) * (4 * s) :=
      mul_le_mul (by linarith) hlog hlog0 (by positivity)
    linarith
  have h2 : (ε * r / 2) * (ε * r / 2) < K^2 * (8 * r * s) := by
    have := mul_self_lt_mul_self (by positivity) h
    have e : K * Real.sqrt ((1 + r) * Real.log (2 + r)) *
        (K * Real.sqrt ((1 + r) * Real.log (2 + r))) = K^2 * ((1 + r) * Real.log (2 + r)) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hX]; ring
    rw [e] at this
    exact this.trans_le (mul_le_mul_of_nonneg_left hX' (by positivity))
  have h3 : ε^2 * s < 32 * K^2 := by
    by_contra hc
    rw [not_lt] at hc
    have s3 : 0 < s^3 := by positivity
    have : K^2 * (8 * r * s) ≤ (ε * r / 2) * (ε * r / 2) := by
      have e₁ : K^2 * (8 * r * s) = 32 * K^2 * (s^3 / 4) := by rw [← hs]; ring
      have e₂ : (ε * r / 2) * (ε * r / 2) = ε^2 * s * (s^3 / 4) := by rw [← hs]; ring
      rw [e₁, e₂]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    linarith
  have h4 : (ε^2 * s)^2 < (32 * K^2)^2 := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
  calc ε^4 * r = (ε^2 * s)^2 := by rw [← hs]; ring
    _ < (32 * K^2)^2 := h4
    _ = 1024 * K^4 := by ring

/-- The exponent of a straight score. -/
lemma tail_min {ε r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 1 ≤ r) :
    ε^2 * r / 8 ≤ min ((ε * r / 2)^2 / (1 + r)) (ε * r / 2) := by
  refine le_min ?_ ?_
  · rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ ε^2 * r := by positivity
    nlinarith
  · have : 0 ≤ ε * r := by positivity
    nlinarith

/-- One radius: the polynomial factor against the square root in the
exponent leaves a geometric term. -/
lemma series_term (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 0 < K ∧ ∃ M : ℕ, ∀ y r : ℝ, 0 < y → 1 ≤ r →
    ∀ j : ℕ, C * (1 + (2:ℝ)^j * r)^C *
        Real.exp (-(y * (r + ((2:ℝ)^j * r)^(1 - (1/2 : ℝ))))) ≤
      K / y^M * Real.exp (-(y * r)) * (1/2)^j := by
  let n := ⌈C⌉₊
  let M := 2 * (n + 1)
  refine ⟨C * 2^n * M.factorial, by positivity, M, fun y r hy hr j => ?_⟩
  have hp : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
  set w := (2:ℝ)^j * r with hw
  have hpw : (2:ℝ)^j ≤ w := by nlinarith
  have w1 : 1 ≤ w := by linarith
  have w0 : 0 < w := by linarith
  set sq := w^(1 - (1/2 : ℝ)) with hsq
  have sq0 : 0 < sq := Real.rpow_pos_of_pos w0 _
  have sqsq : sq * sq = w := by
    rw [hsq, ← Real.rpow_add w0]; norm_num
  have e₁ : (1 + w)^C ≤ (2 * w)^n := by
    calc (1 + w)^C ≤ (2 * w)^C := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ ≤ (2 * w)^(n:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil C)
      _ = (2 * w)^n := Real.rpow_natCast _ _
  have e₂ : Real.exp (-(y * (r + sq))) = Real.exp (-(y * r)) * Real.exp (-(y * sq)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e₃ : Real.exp (-(y * sq)) ≤ M.factorial / (y^M * w^(n+1)) := by
    have := exp_neg_le_pow (mul_pos hy sq0) M
    have e : (y * sq)^M = y^M * w^(n+1) := by
      rw [mul_pow]; congr 1
      simp only [M]
      rw [pow_mul, pow_two, sqsq]
    rwa [e] at this
  have hE : 0 < Real.exp (-(y * r)) := Real.exp_pos _
  have e₄ : 1 / w ≤ (1/2 : ℝ)^j := by
    rw [one_div_pow, one_div, one_div]
    exact inv_anti₀ (by positivity) hpw
  rw [e₂]
  calc C * (1 + w)^C * (Real.exp (-(y * r)) * Real.exp (-(y * sq)))
      ≤ C * (2 * w)^n * (Real.exp (-(y * r)) * (M.factorial / (y^M * w^(n+1)))) := by gcongr
    _ = C * 2^n * M.factorial / y^M * Real.exp (-(y * r)) * (1 / w) := by
        rw [mul_pow, pow_succ]; field_simp
    _ ≤ C * 2^n * M.factorial / y^M * Real.exp (-(y * r)) * (1/2)^j := by gcongr

/-- A probability bounded with a negative power of y in front is bounded with
y² in the exponent. -/
lemma absorb (M : ℕ) (K₁ : ℝ) (hK₁ : 0 ≤ K₁) : ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ y r p : ℝ, 0 < y → y ≤ 1 →
    0 ≤ r → p ≤ 1 → p ≤ K₁ / y^M * Real.exp (-(y * r)) → p ≤ K₂ * Real.exp (-(y^2 * r / 2)) := by
  refine ⟨Real.exp 1 + K₁ * M.factorial * 2^M, by positivity, fun y r p hy hy1 hr hp hb => ?_⟩
  have hE : 0 < Real.exp (-(y^2 * r / 2)) := Real.exp_pos _
  have hK : 0 ≤ K₁ * M.factorial * 2^M := by positivity
  rw [add_mul]
  by_cases hc : y^2 * r ≤ 1
  · have : 1 ≤ Real.exp 1 * Real.exp (-(y^2 * r / 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have := mul_nonneg hK hE.le
    linarith
  · rw [not_le] at hc
    have hx : 0 < 1 / (2 * y) := by positivity
    have h1 : 1 / (2 * y) ≤ y * r / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : Real.exp (-(y * r / 2)) ≤ M.factorial * (2^M * y^M) := by
      have := exp_neg_le_pow hx M
      have e : (M.factorial : ℝ) / (1 / (2 * y))^M = M.factorial * (2^M * y^M) := by
        rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]
      rw [e] at this
      exact (Real.exp_le_exp.2 (by linarith)).trans this
    have h3 : Real.exp (-(y * r / 2)) ≤ Real.exp (-(y^2 * r / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have e : Real.exp (-(y * r)) = Real.exp (-(y * r / 2)) * Real.exp (-(y * r / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have yM : 0 < y^M := by positivity
    have h4 : K₁ / y^M * Real.exp (-(y * r)) ≤ K₁ * M.factorial * 2^M * Real.exp (-(y^2 * r / 2)) := by
      rw [e]
      calc K₁ / y^M * (Real.exp (-(y * r / 2)) * Real.exp (-(y * r / 2)))
          ≤ K₁ / y^M * (M.factorial * (2^M * y^M) * Real.exp (-(y^2 * r / 2))) := by gcongr
        _ = K₁ * M.factorial * 2^M * Real.exp (-(y^2 * r / 2)) := by field_simp
    have := mul_nonneg (Real.exp_pos 1).le hE.le
    linarith

end Traced

end TetrominoDeposition.Cell
