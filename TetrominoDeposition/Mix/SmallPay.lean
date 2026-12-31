/-
Le Chen. Last step: the gain at small sticky fractions, and L:power-log,
from the gain at each price. With x = log(2+s) and α x³ ≤ 1 the box has about C x sites, the
share of deleted layers is of order x⁻², and the mesh g has α g² of order x⁻²/log x. The gain
is then of order x⁻⁷/log x. Hypothesis: PaySum. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PaySumTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell

universe v

/-- The logarithm of the box size is small against x. -/
lemma box_log {C x : ℝ} (hC : 1 ≤ C) (hx : (16*C^5)^2 ≤ x) : 4*C^4*Real.log (4*C*x) ≤ x := by
  have hC0 : 0 < C := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hr : 16*C^5 ≤ √x := Real.le_sqrt_of_sq_le hx
  have hs : √x*√x = x := Real.mul_self_sqrt hx0.le
  have hy : 0 < √(4*C*x) := Real.sqrt_pos.2 (by positivity)
  have h1 : Real.log (4*C*x) ≤ 2*√(4*C*x) := by
    have h₂ : Real.log (4*C*x) = 2*Real.log (√(4*C*x)) := by
      rw [Real.log_sqrt (by positivity)]
      ring
    linarith [Real.log_le_self hy.le]
  have h2 : √(4*C*x) ≤ 2*C*√x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hx0.le]
    have : C ≤ C^2 := by nlinarith
    nlinarith
  calc 4*C^4*Real.log (4*C*x) ≤ 4*C^4*(2*(2*C*√x)) := by gcongr; linarith
    _ = 16*C^5*√x := by ring
    _ ≤ √x*√x := by gcongr
    _ = x := hs

/-- **The gain at fractions below the inverse cube of the logarithm**, from the gain at each
price. -/
theorem small_pay (h : PaySum.{v}) : ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ α : unitInterval,
    0 < (α:ℝ) → ∀ s : ℝ, s₀ ≤ s → (α:ℝ)*Real.log (2+s)^3 ≤ 1 → GoodPay.{v} c α s := by
  obtain ⟨C,hC,h⟩ := h
  have hC0 : 0 < C := by linarith
  obtain ⟨s₀,hs₀,hl⟩ := log_large ((16*C^5)^2)
  refine ⟨1/(512*C^11),s₀,by positivity,hs₀,fun α hα s hs hαx => ?_⟩
  have hs1 : 1 ≤ s := hs₀.trans hs
  have hX := hl s hs
  set x := Real.log (2+s) with hxd
  have hC5 : 1 ≤ C^5 := one_le_pow₀ hC
  have hx256 : 256 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hbox := box_log hC hX
  let l := ⌈C*x⌉₊
  have hl1 : C*x ≤ (l:ℝ) := Nat.le_ceil _
  have hCx : x ≤ C*x := by nlinarith
  have hl2 : (l:ℝ) ≤ 2*C*x := by
    have : (l:ℝ) < C*x+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hl0 : (0:ℝ) < l := by linarith
  let m := Real.log (2*l)
  have hm1 : 1 ≤ m := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  have hm0 : 0 < m := by linarith
  have hm2 : 4*C^4*m ≤ x := by
    refine le_trans ?_ hbox
    have : m ≤ Real.log (4*C*x) := Real.log_le_log (by positivity) (by linarith)
    gcongr
  have hC4 : 1 ≤ C^4 := one_le_pow₀ hC
  have hmx : m ≤ x := by nlinarith
  have hlx : Real.log l ≤ x := (Real.log_le_log hl0 (by linarith)).trans hmx
  let a : ℝ := 1/(4*C^3*x^2)
  have ha : 0 < a := by positivity
  have hax : a*(4*C^3*x^2) = 1 := one_div_mul_cancel (by positivity)
  -- the fraction is small against the share of layers
  have hαa : C*α*m ≤ a := by
    rw [le_div_iff₀ (by positivity)]
    calc C*α*m*(4*C^3*x^2) = α*x^2*(4*C^4*m) := by ring
      _ ≤ α*x^2*x := by gcongr
      _ = α*x^3 := by ring
      _ ≤ 1 := hαx
  let g : ℝ := √(a/(C*α*m))
  have hg : g^2 = a/(C*α*m) := Real.sq_sqrt (by positivity)
  have hg1 : 1 ≤ g := Real.one_le_sqrt.2 ((one_le_div (by positivity)).2 hαa)
  have hg0 : 0 < g := by linarith
  have hαg : (α:ℝ)*g^2 = a/(C*m) := by
    rw [hg]
    field_simp
  have ha1 : a ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    have h3 : 1 ≤ C^3 := one_le_pow₀ hC
    have h4 : 1 ≤ x^2 := one_le_pow₀ hx1
    nlinarith
  have key := h α hα s a (2*C*x) g l hs1 ha hg1 hl1
    (by
      rw [Real.log_mul (by positivity) hl0.ne']
      calc C*(x+Real.log l) ≤ C*(x+x) := by gcongr
        _ = 2*C*x := by ring)
    (by
      calc C*a*(l:ℝ)^2 ≤ C*a*(2*C*x)^2 := by gcongr
        _ = a*(4*C^3*x^2) := by ring
        _ ≤ 1 := hax.le)
    (by
      calc C*a*l*(2*C*x) ≤ C*a*(2*C*x)*(2*C*x) := by gcongr
        _ = a*(4*C^3*x^2) := by ring
        _ ≤ 1 := hax.le)
    (by
      calc C*α*l*(2*C*x) ≤ C*α*(2*C*x)*(2*C*x) := by gcongr
        _ = α*x^2*(4*C^3) := by ring
        _ ≤ α*x^2*x := by
          have : 4*C^3 ≤ x := by
            refine le_trans ?_ hm2
            have : C^3 ≤ C^4 := pow_le_pow_right₀ hC (by norm_num)
            nlinarith
          gcongr
        _ = α*x^3 := by ring
        _ ≤ 1 := hαx)
    hαa
    (by
      calc C*α*g^2*Real.log (2*l) = C*m*(α*g^2) := by ring
        _ = a := by rw [hαg]; field_simp
        _ ≤ a := le_rfl)
  refine ⟨g,_,hg0,by positivity,?_,?_,key⟩
  · rw [← Real.sqrt_sq hg0.le,← Real.sqrt_mul hα.le,hαg]
    refine Real.sqrt_le_one.2 (div_le_one_of_le₀ (ha1.trans ?_) (by positivity))
    nlinarith
  · have hq : logGain α s ≤ 2/x^4 := by
      change (α:ℝ)/x + 1/x^4 ≤ _
      have : (α:ℝ)/x ≤ 1/x^4 := by
        rw [div_le_div_iff₀ hx0 (by positivity)]
        calc (α:ℝ)*x^4 = α*x^3*x := by ring
          _ ≤ 1*x := by gcongr
      calc (α:ℝ)/x + 1/x^4 ≤ 1/x^4 + 1/x^4 := by gcongr
        _ = 2/x^4 := by ring
    have hq0 : 0 ≤ logGain α s := by
      change 0 ≤ (α:ℝ)/x + 1/x^4
      positivity
    have e : (α:ℝ)*(g*(a*g/(C*(l:ℝ)^3))) = a^2/(C^2*m*(l:ℝ)^3) := by
      rw [show (α:ℝ)*(g*(a*g/(C*(l:ℝ)^3))) = α*g^2*(a/(C*(l:ℝ)^3)) by ring,hαg]
      field_simp
    rw [e]
    calc 1/(512*C^11)*logGain α s^2 ≤ 1/(512*C^11)*(2/x^4)^2 := by gcongr
      _ = a^2/(C^2*x*(2*C*x)^3) := by
        change _ = (1/(4*C^3*x^2))^2/_
        field_simp
        norm_num
      _ ≤ a^2/(C^2*m*(l:ℝ)^3) := by gcongr

lemma GoodPay.mono {c c' : ℝ} {α : unitInterval} {s : ℝ} (hc : c' ≤ c)
    (h : GoodPay.{v} c α s) : GoodPay.{v} c' α s := by
  obtain ⟨w,δ,h1,h2,h3,h4,h5⟩ := h
  exact ⟨w,δ,h1,h2,h3,(mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans h4,h5⟩

/-- **L:power-log for 0 < α ≤ 1**, from the gain at each price. -/
theorem uniformLog_of_pay (h : PaySum.{v}) : UniformLog.{v} := by
  obtain ⟨c₁,s₁,hc₁,-,h₁⟩ := small_pay h
  obtain ⟨c₂,s₂,hc₂,-,h₂⟩ := moderate_pay.{v}
  refine uniformLog_of ⟨min c₁ c₂,max s₁ s₂,lt_min hc₁ hc₂,fun α hα s hs => ?_⟩
  rcases le_total ((α:ℝ)*Real.log (2+s)^3) 1 with hx | hx
  · exact (h₁ α hα s ((le_max_left _ _).trans hs) hx).mono (min_le_left _ _)
  · exact (h₂ α hα s ((le_max_right _ _).trans hs) hx).mono (min_le_right _ _)

end TetrominoDeposition.Mix
