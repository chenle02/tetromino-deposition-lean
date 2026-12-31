/-
Scalar absorption of polynomial prefactors into exponential decay, for converting local
cover bounds with `(1 + S)^D` factors into the pure-exponential dyadic form used by
`UniformRange` and `UniformSpatialSlope`. Only Mathlib is imported.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

open Real

namespace TetrominoDeposition.Mix.SlopeRange

lemma pow_le_const_mul_exp (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 ≤ x → x ^ q ≤ M * Real.exp (ε * x) := by
  have hεq : (0 : ℝ) < ε ^ q := pow_pos hε q
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  refine ⟨(q.factorial : ℝ) / ε ^ q, div_pos hfac hεq, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (ε * x) (mul_nonneg hε.le hx) q
  rw [mul_pow, div_le_iff₀ hfac] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hεq]
  linear_combination h

lemma one_add_pow_mul_exp_le {q : ℕ} {b' : ℝ} (hb' : 0 < b') :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ q * Real.exp (-(b' * x)) ≤ C' * Real.exp (-(c' * x)) := by
  let c' := b' / 2
  have hc' : 0 < c' := by dsimp [c']; linarith
  obtain ⟨M, hM, hMp⟩ := pow_le_const_mul_exp q hc'
  let C' := (2 : ℝ) ^ q * (M + 1) * Real.exp b'
  have hC' : 0 < C' := by
    dsimp [C']
    positivity
  have hCeq : ∀ x : ℝ, C' * Real.exp (-(c' * x)) =
      ((2 : ℝ) ^ q * (M + 1)) * Real.exp (b' - c' * x) := by
    intro x
    dsimp [C']
    rw [show b' - c' * x = b' + -(c' * x) by ring, Real.exp_add]
    ring
  have hCcoef : (2 : ℝ) ^ q * M ≤ C' := by
    have h2q : (0 : ℝ) < 2 ^ q := by positivity
    have hexp1 : (1 : ℝ) ≤ Real.exp b' := Real.one_le_exp hb'.le
    calc (2 : ℝ) ^ q * M ≤ (2 : ℝ) ^ q * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) h2q.le
      _ = ((2 : ℝ) ^ q * (M + 1)) * 1 := by ring
      _ ≤ ((2 : ℝ) ^ q * (M + 1)) * Real.exp b' :=
          mul_le_mul_of_nonneg_left hexp1 (mul_nonneg h2q.le (by linarith : (0 : ℝ) ≤ M + 1))
      _ = C' := rfl
  refine ⟨C', c', hC', hc', fun x hx => ?_⟩
  by_cases hx1 : x ≤ 1
  · have hpow : (1 + x) ^ q ≤ (2 : ℝ) ^ q :=
      pow_le_pow_left₀ (by linarith) (by linarith) q
    have hexp1 : Real.exp (-(b' * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hM1 : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ q * (M + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have hexp0 : (1 : ℝ) ≤ Real.exp (b' - c' * x) := by
      apply Real.one_le_exp
      dsimp [c']
      nlinarith
    calc (1 + x) ^ q * Real.exp (-(b' * x)) ≤ (2 : ℝ) ^ q * 1 :=
          mul_le_mul hpow hexp1 (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ q * 1 := rfl
      _ ≤ ((2 : ℝ) ^ q * (M + 1)) * Real.exp (b' - c' * x) :=
          mul_le_mul hM1 hexp0 zero_le_one (by positivity)
      _ = C' * Real.exp (-(c' * x)) := (hCeq x).symm
  · have hpow : (1 + x) ^ q ≤ (2 : ℝ) ^ q * x ^ q := by
      have h1 : (1 + x) ^ q ≤ (2 * x) ^ q :=
        pow_le_pow_left₀ (by linarith) (by linarith) q
      rw [mul_pow] at h1
      exact h1
    have hexp_id : Real.exp (c' * x) * Real.exp (-(b' * x)) = Real.exp (-(c' * x)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c']
      ring
    calc (1 + x) ^ q * Real.exp (-(b' * x))
        ≤ ((2 : ℝ) ^ q * x ^ q) * Real.exp (-(b' * x)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ ((2 : ℝ) ^ q * (M * Real.exp (c' * x))) * Real.exp (-(b' * x)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (hMp x hx) (by positivity)
      _ = ((2 : ℝ) ^ q * M) * Real.exp (-(c' * x)) := by
          calc _ = ((2 : ℝ) ^ q * M) * (Real.exp (c' * x) * Real.exp (-(b' * x))) := by ring
            _ = _ := by rw [hexp_id]
      _ ≤ C' * Real.exp (-(c' * x)) :=
          mul_le_mul_of_nonneg_right hCcoef (Real.exp_pos _).le

end TetrominoDeposition.Mix.SlopeRange
