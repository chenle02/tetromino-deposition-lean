/-
Le Chen. The conditions of `PaySum` give those of the event G and of `WindowPay`. Book,
Chapter 14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.PaySumTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- One constant for all conditions. -/
def payConstant (Λ C₁ C₂ : ℝ) : ℝ := 156*Λ + 2*C₁ + 324*C₂ + 2

/-- The conditions of `PaySum` give those of `good_prob` and `WindowPay`. -/
lemma pay_constants {Λ C₁ C₂ α s a r g : ℝ} {l : ℕ} (hΛ : 1 ≤ Λ) (hC₁ : 1 ≤ C₁) (hC₂ : 0 < C₂)
    (hα : 0 < α) (hs : 1 ≤ s) (ha : 0 < a) (hg : 1 ≤ g)
    (h₁ : payConstant Λ C₁ C₂*Real.log (2+s) ≤ l)
    (h₂ : payConstant Λ C₁ C₂*Real.log ((2+s)*l) ≤ r)
    (h₃ : payConstant Λ C₁ C₂*a*(l:ℝ)^2 ≤ 1) (h₄ : payConstant Λ C₁ C₂*a*l*r ≤ 1)
    (h₅ : payConstant Λ C₁ C₂*α*l*r ≤ 1)
    (h₆ : payConstant Λ C₁ C₂*α*Real.log (2*l) ≤ a)
    (h₇ : payConstant Λ C₁ C₂*α*g^2*Real.log (2*l) ≤ a) :
    2 ≤ l ∧ 1 ≤ r ∧ C₁*Real.log (2+⌈s⌉₊) ≤ l ∧ C₁*Real.log ((2+⌈s⌉₊)*l) ≤ r ∧ a ≤ 1/8 ∧
      a*Λ*(4*l)^2 ≤ 1 ∧ a*Λ*(4*l)*r ≤ 1 ∧ C₂*Real.log (8*l) ≤ r ∧
      C₂*Real.log (8*l) ≤ a*(1/(12*α)) ∧
      C₂*(⌈2*g⌉₊:ℝ)^2*Real.log (8*l) ≤ a*(1/(12*α)) ∧ 156*Λ*(α*l*r) ≤ 1 := by
  generalize hC : payConstant Λ C₁ C₂ = C at *
  unfold payConstant at hC
  have c₁ : 2 ≤ C := by linarith
  have hM := (Nat.ceil_lt_add_one (show 0 ≤ s by linarith)).le
  have hw := (Nat.ceil_lt_add_one (show 0 ≤ 2*g by linarith)).le
  have one : ∀ {z : ℝ}, 3 ≤ z → 1 ≤ Real.log z := fun hz =>
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans hz)
  have two : ∀ {z z' : ℝ} (k : ℕ), 0 < z → z ≤ z'^k → Real.log z ≤ k*Real.log z' :=
    fun k h h' => (Real.log_le_log h h').trans_eq (Real.log_pow _ _)
  have s₁ := one (show 3 ≤ 2+s by linarith)
  have hl : (2:ℝ) ≤ l := by nlinarith
  have x₁ : 6 ≤ (2+s)*l := by nlinarith
  have s₂ := one (show 3 ≤ (2+s)*l by linarith)
  have hr : 2 ≤ r := by nlinarith
  have hal : 0 < a*(l:ℝ)^2 := by positivity
  have t₁ := two 2 (show (0:ℝ) < 2+⌈s⌉₊ by positivity) (show _ ≤ (2+s)^2 by nlinarith)
  have t₂ := two 2 (show (0:ℝ) < (2+⌈s⌉₊)*l by positivity) (show _ ≤ ((2+s)*l)^2 by
    have : (2+(⌈s⌉₊:ℝ))*l ≤ (3+s)*l := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      linarith
    nlinarith)
  have t₃ := two 2 (show (0:ℝ) < 8*l by linarith) (show _ ≤ ((2+s)*l)^2 by nlinarith)
  have t₄ := two 3 (show (0:ℝ) < 8*l by linarith) (show _ ≤ (2*(l:ℝ))^3 by
    nlinarith [sq_nonneg (l:ℝ)])
  push_cast at t₁ t₂ t₃ t₄
  have s₄ := one (show 3 ≤ 2*(l:ℝ) by linarith)
  have s₃ : 0 ≤ Real.log (8*l) := (one (show 3 ≤ 8*(l:ℝ) by linarith)).trans' zero_le_one
  have e : a*(1/(12*α)) = a/(12*α) := by ring
  refine ⟨by exact_mod_cast hl,by linarith,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc _ ≤ C₁*(2*Real.log (2+s)) := by gcongr
      _ = 2*C₁*Real.log (2+s) := by ring
      _ ≤ C*Real.log (2+s) := by gcongr; linarith
      _ ≤ l := h₁
  · calc _ ≤ C₁*(2*Real.log ((2+s)*l)) := by gcongr
      _ = 2*C₁*Real.log ((2+s)*l) := by ring
      _ ≤ C*Real.log ((2+s)*l) := by gcongr; linarith
      _ ≤ r := h₂
  · have : 2*(a*2^2) ≤ C*(a*(l:ℝ)^2) := by gcongr
    linarith
  · calc a*Λ*(4*l)^2 = 16*Λ*(a*(l:ℝ)^2) := by ring
      _ ≤ C*(a*(l:ℝ)^2) := by gcongr; linarith
      _ ≤ 1 := by linarith
  · calc a*Λ*(4*l)*r = 4*Λ*(a*l*r) := by ring
      _ ≤ C*(a*l*r) := by gcongr; linarith
      _ ≤ 1 := by linarith
  · calc _ ≤ C₂*(2*Real.log ((2+s)*l)) := by gcongr
      _ = 2*C₂*Real.log ((2+s)*l) := by ring
      _ ≤ C*Real.log ((2+s)*l) := by gcongr; linarith
      _ ≤ r := h₂
  · rw [e,le_div_iff₀ (by positivity)]
    calc C₂*Real.log (8*l)*(12*α) ≤ C₂*(3*Real.log (2*l))*(12*α) := by gcongr
      _ = 36*C₂*(α*Real.log (2*l)) := by ring
      _ ≤ C*(α*Real.log (2*l)) := by gcongr; linarith
      _ ≤ a := by linarith
  · rw [e,le_div_iff₀ (by positivity)]
    calc C₂*(⌈2*g⌉₊:ℝ)^2*Real.log (8*l)*(12*α)
        ≤ C₂*(3*g)^2*(3*Real.log (2*l))*(12*α) := by gcongr; linarith
      _ = 324*C₂*(α*g^2*Real.log (2*l)) := by ring
      _ ≤ C*(α*g^2*Real.log (2*l)) := by gcongr; linarith
      _ ≤ a := by linarith
  · calc 156*Λ*(α*l*r) ≤ C*(α*l*r) := by gcongr; linarith
      _ ≤ 1 := by linarith

end TetrominoDeposition.Mix
