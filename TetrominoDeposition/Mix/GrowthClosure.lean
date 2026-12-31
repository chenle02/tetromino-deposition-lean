/-
Le Chen. Statement A of unit F4 from the gain at each price. With x = s^(1/60) the box has
about x³ sites, the share of deleted layers is x^(-9), and the mesh g has α g² = x^(-12).
Hypotheses: PaySum and UniformScore.
-/
module

public import TetrominoDeposition.Mix.GrowthReduction
public import TetrominoDeposition.Mix.PaySumTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell

universe v

/-- The logarithm of all sizes is small against x. -/
lemma size_log {C x : ℝ} (hC : 1 ≤ C) (hx : (2048*C^2)^2 ≤ x) :
    16*C^2*Real.log (6*x^63) ≤ x := by
  have hC2 : 1 ≤ C^2 := one_le_pow₀ hC
  have h1 : (6:ℝ) ≤ (2048*C^2)^2 := by nlinarith
  have hx6 : 6 ≤ x := h1.trans hx
  have hx0 : 0 < x := by linarith
  have hr : 2048*C^2 ≤ √x := Real.le_sqrt_of_sq_le hx
  have hs : √x*√x = x := Real.mul_self_sqrt hx0.le
  have hl : Real.log (6*x^63) ≤ 128*√x := by
    have h₁ : Real.log (6*x^63) ≤ Real.log (x^64) := by
      refine Real.log_le_log (by positivity) ?_
      rw [pow_succ' x 63]
      exact mul_le_mul_of_nonneg_right hx6 (by positivity)
    have h₂ : Real.log x = 2*Real.log (√x) := by
      rw [Real.log_sqrt hx0.le]
      ring
    have h₃ := Real.log_le_self (Real.sqrt_nonneg x)
    rw [Real.log_pow,h₂] at h₁
    push_cast at h₁
    linarith
  calc 16*C^2*Real.log (6*x^63) ≤ 16*C^2*(128*√x) := by gcongr
    _ = 2048*C^2*√x := by ring
    _ ≤ √x*√x := by gcongr
    _ = x := hs

/-- **The gain at small fractions** from the gain at each price. -/
theorem small_of_pay (h : PaySum.{v}) : SmallGain.{v} := by
  obtain ⟨C,hC,h⟩ := h
  have hC0 : 0 < C := by linarith
  let X : ℝ := (2048*C^2)^2
  have hX : 6 ≤ X := by
    have : 1 ≤ C^2 := one_le_pow₀ hC
    change 6 ≤ (2048*C^2)^2
    nlinarith
  refine ⟨1/(8*C),X^60,by positivity,fun α hα s hs hx => ?_⟩
  have hs1 : 1 ≤ s := (one_le_pow₀ (by linarith)).trans hs
  have hs0 : 0 < s := by linarith
  let x : ℝ := s^(1/60:ℝ)
  have hXx : X ≤ x := by
    have := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0:ℝ) ≤ 1/60)
    rwa [← Real.rpow_natCast,← Real.rpow_mul (by linarith),show ((60:ℕ):ℝ)*(1/60) = 1 by norm_num,
      Real.rpow_one] at this
  have hx6 : 6 ≤ x := hX.trans hXx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have pw (n : ℕ) : x^n = s^((n:ℝ)/60) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs0.le]
    congr 1
    ring
  have hsx : s = x^60 := by
    rw [pw]
    norm_num
  have hα' : (α:ℝ) ≤ (x^20)⁻¹ := by
    rw [pw,← Real.rpow_neg hs0.le]
    refine hx.le.trans (le_of_eq ?_)
    norm_num
  let m := Real.log (6*x^63)
  have hm : 16*C^2*m ≤ x := size_log hC hXx
  have hm1 : 1 ≤ m := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : 1 ≤ x^63 := one_le_pow₀ hx1
    linarith [Real.exp_one_lt_three]
  have hCm : C*m ≤ C^2*m := by
    have : C ≤ C^2 := by nlinarith
    gcongr
  have hCC : C ≤ C^2*m := by nlinarith
  let l := ⌈x^3⌉₊
  have hl : x^3 ≤ (l:ℝ) := Nat.le_ceil _
  have hx3 : 1 ≤ x^3 := one_le_pow₀ hx1
  have hl' : (l:ℝ) ≤ 2*x^3 := by
    have : (l:ℝ) < x^3+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hl0 : (0:ℝ) < l := by linarith
  have hs2 : 2+s ≤ 3*x^60 := by
    rw [← hsx]
    linarith
  have L₁ : Real.log (2+s) ≤ m := by
    refine Real.log_le_log (by linarith) (hs2.trans ?_)
    have : x^60 ≤ x^63 := pow_le_pow_right₀ hx1 (by norm_num)
    have : 0 < x^60 := by positivity
    linarith
  have L₂ : Real.log ((2+s)*l) ≤ m := by
    refine Real.log_le_log (by positivity) ((mul_le_mul hs2 hl' hl0.le (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  have L₃ : Real.log (2*l) ≤ m := by
    refine Real.log_le_log (by positivity) ?_
    have : x^3 ≤ x^63 := pow_le_pow_right₀ hx1 (by norm_num)
    linarith
  have L₀ : 0 ≤ Real.log (2*l) := Real.log_nonneg (by linarith)
  let g : ℝ := √((x^12)⁻¹/α)
  have hg : g^2 = (x^12)⁻¹/α := Real.sq_sqrt (by positivity)
  have hg0 : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hαg : (α:ℝ)*g^2 = (x^12)⁻¹ := by
    rw [hg]
    field_simp
  have hg1 : 1 ≤ g := by
    refine Real.one_le_sqrt.2 ((one_le_div hα).2 (hα'.trans ?_))
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have key := h α hα s (x^9)⁻¹ (C*m) g l hs1 (by positivity) hg1
    ((mul_le_mul_of_nonneg_left L₁ hC0.le).trans (by
      have : x ≤ x^3 := le_self_pow₀ hx1 (by norm_num)
      linarith))
    (mul_le_mul_of_nonneg_left L₂ hC0.le)
    (by
      calc C*(x^9)⁻¹*(l:ℝ)^2 ≤ C*(x^9)⁻¹*(2*x^3)^2 := by gcongr
        _ = 4*C*(x^3)⁻¹ := by field_simp; ring
        _ ≤ x^3*(x^3)⁻¹ := by
          have : x ≤ x^3 := le_self_pow₀ hx1 (by norm_num)
          gcongr
          linarith
        _ = 1 := mul_inv_cancel₀ (by positivity))
    (by
      calc C*(x^9)⁻¹*l*(C*m) ≤ C*(x^9)⁻¹*(2*x^3)*(C*m) := by gcongr
        _ = 2*C^2*m*(x^6)⁻¹ := by field_simp
        _ ≤ x^6*(x^6)⁻¹ := by
          have : x ≤ x^6 := le_self_pow₀ hx1 (by norm_num)
          have : 0 ≤ C^2*m := by positivity
          gcongr
          linarith
        _ = 1 := mul_inv_cancel₀ (by positivity))
    (by
      calc C*α*l*(C*m) ≤ C*(x^20)⁻¹*(2*x^3)*(C*m) := by gcongr
        _ = 2*C^2*m*(x^17)⁻¹ := by field_simp
        _ ≤ x^17*(x^17)⁻¹ := by
          have : x ≤ x^17 := le_self_pow₀ hx1 (by norm_num)
          have : 0 ≤ C^2*m := by positivity
          gcongr
          linarith
        _ = 1 := mul_inv_cancel₀ (by positivity))
    (by
      calc C*α*Real.log (2*l) ≤ C*(x^20)⁻¹*m := by gcongr
        _ = C*m*(x^20)⁻¹ := by ring
        _ ≤ x^11*(x^20)⁻¹ := by
          have : x ≤ x^11 := le_self_pow₀ hx1 (by norm_num)
          gcongr
          linarith
        _ = (x^9)⁻¹ := by field_simp)
    (by
      calc C*α*g^2*Real.log (2*l) = C*Real.log (2*l)*(α*g^2) := by ring
        _ ≤ C*m*(α*g^2) := by gcongr
        _ = C*m*(x^12)⁻¹ := by rw [hαg]
        _ ≤ x^3*(x^12)⁻¹ := by
          have : x ≤ x^3 := le_self_pow₀ hx1 (by norm_num)
          gcongr
          linarith
        _ = (x^9)⁻¹ := by field_simp)
  refine ⟨g,_,hg0,by positivity,?_,?_,key⟩
  · rw [← Real.sqrt_sq hg0.le,← Real.sqrt_mul hα.le,hαg]
    exact Real.sqrt_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hx1))
  · have hs7 : s^(-(7/10):ℝ) = (x^42)⁻¹ := by
      rw [pw,← Real.rpow_neg hs0.le]
      norm_num
    have e : (α:ℝ)*(g*((x^9)⁻¹*g/(C*(l:ℝ)^3))) = (x^12)⁻¹*(x^9)⁻¹/(C*(l:ℝ)^3) := by
      rw [← hαg]
      ring
    rw [e,hs7]
    calc 1/(8*C)*(x^42)⁻¹ ≤ 1/(8*C)*(x^30)⁻¹ := by
          have : x^30 ≤ x^42 := pow_le_pow_right₀ hx1 (by norm_num)
          gcongr
      _ = (x^12)⁻¹*(x^9)⁻¹/(C*(2*x^3)^3) := by field_simp; ring
      _ ≤ (x^12)⁻¹*(x^9)⁻¹/(C*(l:ℝ)^3) := by gcongr

/-- **Statement A** from the two inputs that are left. -/
theorem growth_of_pay (h : PaySum.{v}) (hs : UniformScore.{v}) : UniformGrowth.{v} :=
  growth_of_small (small_of_pay h) hs

end TetrominoDeposition.Mix
