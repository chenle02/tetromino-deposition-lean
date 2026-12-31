/-
Le Chen. The constants of the count. For a slab at least a constant times b^(−D)
long, D at least 4, the rounding cost is below a small part of the gain and the number of
pairs of grid windows is absorbed in the exponent. Real analysis only. Book, Chapter 15.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Cell

namespace Return

/-- The constant depends on the lower bound c of the rate only. -/
theorem count_absorb {c : ℝ} (hc : 0 < c) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ D : ℝ, 4 ≤ D → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ w L : ℕ, (w:ℝ) ≤ L → C₁ * b^(-D) ≤ L →
      1 ≤ L ∧ 115200 ≤ b * L ∧
      ((2*(w:ℝ)+1) * ((L:ℝ)+1)^2)^2 ≤ Real.exp (0.11 * L * (c * b^2)) := by
  have o := (isLittleO_pow_exp_pos_mul_atTop (k := 12) (show 0 < 0.11 * c by positivity)).bound
    (show (0:ℝ) < 1/144 by norm_num)
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 o
  refine ⟨max 115200 ((max x₀ 1)^2),le_max_of_le_left (by norm_num),
    fun D hD b hb hb1 w L hw hL => ?_⟩
  set C₁ := max (115200:ℝ) ((max x₀ 1)^2) with hC₁
  have hC : (115200:ℝ) ≤ C₁ := le_max_left _ _
  have hb4 : 0 < b^4 := by positivity
  have hpow : (b^4)⁻¹ ≤ b^(-D) := by
    have a := Real.rpow_le_rpow_of_exponent_ge hb hb1 (show -D ≤ -(4:ℕ) by push_cast; linarith)
    rwa [Real.rpow_neg hb.le, Real.rpow_natCast] at a
  have h₁ : C₁ ≤ b^4 * L := by
    have a : C₁ * (b^4)⁻¹ ≤ L := (mul_le_mul_of_nonneg_left hpow (by linarith)).trans hL
    calc C₁ = b^4 * (C₁ * (b^4)⁻¹) := by field_simp
      _ ≤ b^4 * L := mul_le_mul_of_nonneg_left a hb4.le
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hCL : C₁ ≤ L := h₁.trans (mul_le_of_le_one_left hL0 (pow_le_one₀ hb.le hb1))
  have hL1 : (1:ℝ) ≤ L := by linarith
  have hbL : b^4 * L ≤ b * L :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one hb.le hb1 (by norm_num)) hL0
  refine ⟨by exact_mod_cast hL1,by linarith,?_⟩
  -- the square root of the length
  obtain ⟨x,hx⟩ : ∃ x, x = Real.sqrt L := ⟨_,rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.sqrt_nonneg _
  have hxx : x^2 = L := by rw [hx, Real.sq_sqrt hL0]
  have hxx₀ : max x₀ 1 ≤ x := by
    rw [hx]
    exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hCL)
  have hbx : 1 ≤ b^2 * x := by
    have : 1 ≤ (b^2 * x)^2 := by
      calc (1:ℝ) ≤ b^4 * L := by linarith
        _ = (b^2 * x)^2 := by rw [← hxx]; ring
    nlinarith [mul_nonneg (sq_nonneg b) hx0]
  have hxL : x ≤ L * b^2 := by
    calc x = 1 * x := (one_mul x).symm
      _ ≤ (b^2 * x) * x := mul_le_mul_of_nonneg_right hbx hx0
      _ = L * b^2 := by rw [← hxx]; ring
  have hcount : (2*(w:ℝ)+1) * ((L:ℝ)+1)^2 ≤ 12 * (L:ℝ)^3 := by
    calc (2*(w:ℝ)+1) * ((L:ℝ)+1)^2 ≤ (3*(L:ℝ)) * (2*(L:ℝ))^2 := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ = 12 * (L:ℝ)^3 := by ring
  have hexp : x^12 ≤ 1/144 * Real.exp (0.11 * c * x) := by
    have a := hx₀ x ((le_max_left _ _).trans hxx₀)
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at a
  calc ((2*(w:ℝ)+1) * ((L:ℝ)+1)^2)^2 ≤ (12 * (L:ℝ)^3)^2 :=
        pow_le_pow_left₀ (by positivity) hcount 2
    _ = 144 * x^12 := by rw [← hxx]; ring
    _ ≤ Real.exp (0.11 * c * x) := by linarith
    _ ≤ Real.exp (0.11 * L * (c * b^2)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hxL (show 0 ≤ 0.11 * c by positivity)
        calc 0.11 * c * x ≤ 0.11 * c * (L * b^2) := this
          _ = 0.11 * L * (c * b^2) := by ring

end Return

end TetrominoDeposition.Cell
