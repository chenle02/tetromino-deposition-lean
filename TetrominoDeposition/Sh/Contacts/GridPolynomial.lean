/-
Le Chen. Polynomial losses on the grid of slabs. Book, Chapter 20.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts.GridRates

variable {p c K x m ℓ y R : ℝ}

lemma ceil_bounds (hp : 0 ≤ p) (hx : 1 ≤ x) :
    x^p ≤ (⌈x^p⌉₊ : ℝ) ∧ (⌈x^p⌉₊ : ℝ) ≤ 2 * x^p := by
  have h := Real.one_le_rpow hx hp
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith)⟩

lemma radius (hp : 0 ≤ p) (hx : 4 ≤ x) (hl : ℓ ≤ x^3)
    (hm : m ≤ 2 * x^p) (hm₀ : 0 ≤ m) :
    x + m*ℓ ≤ x^(p+4) := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hpow : x ≤ x^(p+3) := Real.self_le_rpow_of_one_le hx₁ (by linarith only [hp])
  have hml : m*ℓ ≤ 2 * x^(p+3) := by
    calc
      _ ≤ m * x^3 := mul_le_mul_of_nonneg_left hl hm₀
      _ ≤ 2 * x^p * x^3 := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by rw [Real.rpow_add hx₀, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, mul_assoc]
  calc
    _ ≤ x^(p+3) * 3 := by linarith only [hpow,hml]
    _ ≤ x^(p+3) * x := mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
    _ = _ := by rw [← Real.rpow_add_one hx₀.ne', show p+3+1 = p+4 by ring]

/-- A single argument xy controls the radius and the extra denominator m+1. -/
lemma price (hp : 0 ≤ p) (hx : 4 ≤ x) (hy : 1 ≤ y) (hK : 1 ≤ K)
    (hk : K ≤ x) (hm : m ≤ R) (hxR : x ≤ R) (hR : R ≤ x^(p+4)) :
    K * (1 + R*y)^K * (m+1) ≤ (x*y)^((p+5)*(K+2)) := by
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hu := one_le_mul_of_one_le_of_one_le hx₁ hy
  have hu₀ := zero_lt_one.trans_le hu
  have hry := le_mul_of_one_le_right (zero_le_one.trans (hx₁.trans hxR)) hy
  have hbase : 1 ≤ 1 + R*y := by linarith only [hry,hxR,hx]
  have hp₁ : 1 ≤ p+4 := by linarith only [hp]
  have hpow : R*y ≤ (x*y)^(p+4) := by
    rw [Real.mul_rpow (zero_le_one.trans hx₁) (zero_le_one.trans hy)]
    exact mul_le_mul hR (Real.self_le_rpow_of_one_le hy hp₁) (zero_le_one.trans hy)
      (by positivity)
  have hdom : 1 + R*y ≤ (x*y)^(p+5) := by
    have ht : 2 ≤ x*y := by
      linarith only [hx,le_mul_of_one_le_right (zero_le_one.trans hx₁) hy]
    rw [show p+5 = (p+4)+1 by ring, Real.rpow_add_one hu₀.ne']
    have hs := Real.one_le_rpow hu (zero_le_one.trans hp₁)
    exact le_trans (by linarith only [hpow,hs] : 1 + R*y ≤ (x*y)^(p+4) * 2)
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have hk' : K ≤ 1 + R*y := by linarith only [hk,hxR,hry]
  have hm' : m+1 ≤ 1 + R*y := by linarith only [hm,hry]
  have hb₀ := zero_lt_one.trans_le hbase
  calc
    _ ≤ K * (1 + R*y)^K * (1 + R*y) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ ≤ (1 + R*y) * (1 + R*y)^K * (1 + R*y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk' (by positivity)) hb₀.le
    _ = (1 + R*y)^(K+2) := by rw [Real.rpow_add hb₀,Real.rpow_two]; ring
    _ ≤ ((x*y)^(p+5))^(K+2) := by
      exact Real.rpow_le_rpow hb₀.le hdom (by linarith only [hK])
    _ = _ := by rw [← Real.rpow_mul hu₀.le]

/-- Explicit threshold for absorbing a power into half of the exponent. -/
lemma poly {u e : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hu : 1 ≤ u)
    (hlarge : (16 * e / c)^8 ≤ u) :
    u^e ≤ Real.exp (c/2 * u^(1/4 : ℝ)) := by
  have hu₀ := zero_lt_one.trans_le hu
  have hbase : 0 ≤ 16 * e / c := by positivity
  have hr := Real.rpow_le_rpow (pow_nonneg hbase 8) hlarge
    (show (0 : ℝ) ≤ 1/8 by norm_num)
  rw [← Real.rpow_natCast_mul hbase, show ((8:ℕ):ℝ) * (1/8) = 1 by norm_num,
    Real.rpow_one, div_le_iff₀ hc] at hr
  have hscale : 8 * e ≤ c / 2 * u^(1/8 : ℝ) := by linarith only [hr]
  rw [Real.rpow_def_of_pos hu₀, Real.exp_le_exp]
  calc
    Real.log u * e ≤ u^(1/8 : ℝ) / (1/8) * e :=
      mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hu₀.le (by norm_num)) he
    _ = 8 * e * u^(1/8 : ℝ) := by ring
    _ ≤ c / 2 * u^(1/8 : ℝ) * u^(1/8 : ℝ) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hu₀, show (1/8:ℝ)+1/8=1/4 by norm_num]

end TetrominoDeposition.Sh.Contacts.GridRates
