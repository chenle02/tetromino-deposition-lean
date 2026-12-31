/-
Le Chen. Row 8B, part 1: the comparisons of scales behind `Ring.Substitution`.
With u = t^(1/3), θ = T^(1/3) and m = √L every scale is a monomial, and each
comparison follows from μθ ≤ m, μm ≤ θ and μu² ≤ W, Wμ ≤ u², where
μ = min(1, a, 1/A) and a, A are the factors of W ≍ t^(2/3).
-/
module

public import TetrominoDeposition.Ring.Substitution.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Crossover

namespace Substitution

/-- Two positive scales agree up to the factor μ³ in both directions. -/
def near (μ y z : ℝ) : Prop := μ^3 * z ≤ y ∧ y * μ^3 ≤ z

/-- A two-sided bound against a scale passes to any μ-near scale. -/
lemma bounds_of_near {μ k K c C x y z : ℝ} (hμ : 0 < μ) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hz : 0 ≤ z) (hc : c ≤ k * μ^3) (hC : K ≤ C * μ^3)
    (h : bounds k K x y) (hn : near μ y z) : bounds c C x z := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨n1, n2⟩ := hn
  have hy : 0 ≤ y := le_trans (mul_nonneg (pow_nonneg hμ.le 3) hz) n1
  have hC0 : 0 ≤ C := by
    have : 0 ≤ C * μ^3 := hK.trans hC
    exact nonneg_of_mul_nonneg_left this (pow_pos hμ 3)
  constructor
  · calc c * z ≤ k * μ^3 * z := mul_le_mul_of_nonneg_right hc hz
      _ = k * (μ^3 * z) := by ring
      _ ≤ k * y := mul_le_mul_of_nonneg_left n1 hk
      _ ≤ x := h1
  · calc x ≤ K * y := h2
      _ ≤ C * μ^3 * y := mul_le_mul_of_nonneg_right hC hy
      _ = C * (y * μ^3) := by ring
      _ ≤ C * z := mul_le_mul_of_nonneg_left n2 hC0

lemma near_refl {μ z : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hz : 0 ≤ z) : near μ z z := by
  have h3 : μ^3 ≤ 1 := pow_le_one₀ hμ.le hμ1
  exact ⟨by nlinarith, by nlinarith⟩

/-- From a ≤ W/u² ≤ A and μ ≤ a, Aμ ≤ 1. -/
lemma mu_bounds {μ a A x y : ℝ} (hy : 0 ≤ y) (hμa : μ ≤ a) (hAμ : A * μ ≤ 1)
    (hμ : 0 < μ) (h : a * y ≤ x ∧ x ≤ A * y) : μ * y ≤ x ∧ x * μ ≤ y := by
  constructor
  · nlinarith [h.1]
  · nlinarith [h.2]

lemma le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y :=
  abs_le_of_sq_le_sq' h hy |>.2

/-- μθ ≤ m from μθ² ≤ m². -/
lemma lin_of_sq {μ θ m : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hm : 0 ≤ m)
    (h : μ * θ^2 ≤ m^2) : μ * θ ≤ m := by
  apply le_of_sq_le hm
  have hμ2 : μ^2 ≤ μ := by nlinarith
  have : μ^2 * θ^2 ≤ μ * θ^2 := mul_le_mul_of_nonneg_right hμ2 (sq_nonneg θ)
  rw [mul_pow]
  linarith

lemma cube {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x^3 ≤ y^3 := pow_le_pow_left₀ hx h 3

variable {μ u θ m W : ℝ}

section core

variable (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hu : 0 < u) (hθ : 0 < θ) (hm : 0 < m)
  (hθm : μ * θ ≤ m) (hmθ : μ * m ≤ θ)

include hμ hθ hm hθm hmθ in
lemma near_T : near μ (θ^3) (m^3) := by
  constructor
  · have := cube (by positivity) hmθ
    nlinarith [this]
  · have := cube (by positivity) hθm
    nlinarith [this]

include hμ hθ hm hθm hmθ in
lemma near_gap : near μ (m / θ^3) (1 / m^2) := by
  have h1 := cube (by positivity) hθm
  have h2 := cube (by positivity) hmθ
  constructor
  · rw [show μ^3 * (1 / m^2) = μ^3 / m^2 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [show m / θ^3 * μ^3 = m * μ^3 / θ^3 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

include hμ hθ hm hθm hmθ in
lemma near_rate1 : near μ (m^2 / θ^3) (1 / m) := by
  have h1 := cube (by positivity) hθm
  have h2 := cube (by positivity) hmθ
  constructor
  · rw [show μ^3 * (1 / m) = μ^3 / m by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [show m^2 / θ^3 * μ^3 = m^2 * μ^3 / θ^3 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

include hμ hθ hm hθm hmθ in
lemma near_rate2 : near μ (1 / θ^3) (1 / m^3) := by
  have h1 := cube (by positivity) hθm
  have h2 := cube (by positivity) hmθ
  constructor
  · rw [show μ^3 * (1 / m^3) = μ^3 / m^3 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [show 1 / θ^3 * μ^3 = μ^3 / θ^3 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end core

end Substitution

end TetrominoDeposition.Ring
