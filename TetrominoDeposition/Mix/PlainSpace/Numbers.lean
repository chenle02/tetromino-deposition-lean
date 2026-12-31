/-
Le Chen. Plain spatial bound: the sum over the scales. Book, Chapter 19,
L:mix-cover, closing bound. With v = b^(2P) Y the exponent of scale j is v 4^j. When b^(4P) Y
≥ 1 every power of the scale is a power of v 4^j.
-/
module

public import TetrominoDeposition.Mix.SlopeRange.ExpAbsorb
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Finset

namespace TetrominoDeposition.Mix.PlainSpace

theorem scale_sum {P A l : ℝ} (hP : 1 ≤ P) (hA : 1 ≤ A) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ b Y : ℝ, 0 < b → b ≤ 1 → 1 ≤ Y → ∀ q : ℝ, q ≤ 1 → ∀ J : ℕ,
      q ≤ 12 * Y * Real.exp (-(l * (b ^ (2 * P) * Y))) + ∑ j ∈ range J,
        1600 * Y * (2 + Y * ((4 : ℝ) ^ (P + 1)) ^ j) ^ A *
          Real.exp (-(l * (b ^ (2 * P) * Y * 4 ^ j))) →
      q ≤ C * Real.exp (-(l / 2 * b ^ (4 * P) * Y)) := by
  let B := 2 + (P + 3) * A
  have hB : 2 ≤ B := by unfold B; nlinarith
  obtain ⟨M,hM,hMx⟩ := SlopeRange.pow_le_const_mul_exp ⌈B⌉₊ (half_pos hl)
  have pay : ∀ W : ℝ, 1 ≤ W → ∀ e : ℝ, e ≤ B →
      W ^ e * Real.exp (-(l * W)) ≤ M * Real.exp (-(l / 2 * W)) := by
    intro W hW e he
    have h₁ : W ^ e ≤ W ^ ⌈B⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hW (he.trans (Nat.le_ceil B))
    have h₂ := h₁.trans (hMx W (zero_le_one.trans hW))
    calc W ^ e * Real.exp (-(l * W)) ≤ M * Real.exp (l / 2 * W) * Real.exp (-(l * W)) :=
          mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
      _ = M * Real.exp (-(l / 2 * W)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let g := Real.exp (-(l / 2))
  have hg : g < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hg0 : 0 < g := Real.exp_pos _
  let K := 1600 * (3 : ℝ) ^ A * M
  have hK : 0 < K := by positivity
  have hgs : 0 < 1 - g := by linarith
  refine ⟨Real.exp (l / 2) + 12 * M + K * (1 - g)⁻¹,by positivity,?_⟩
  intro b Y hb hb1 hY q hq J hsum
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hb4 : 0 < b ^ (4 * P) := Real.rpow_pos_of_pos hb _
  have hb2 : 0 < b ^ (2 * P) := Real.rpow_pos_of_pos hb _
  have h42 : b ^ (4 * P) ≤ b ^ (2 * P) :=
    Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  have sq : b ^ (4 * P) = b ^ (2 * P) * b ^ (2 * P) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  have rest : 0 ≤ 12 * M + K * (1 - g)⁻¹ := by positivity
  rcases le_total (b ^ (4 * P) * Y) 1 with hs | hs
  · -- the bound is at least one
    refine hq.trans ?_
    have h₁ : Real.exp (-(l / 2)) ≤ Real.exp (-(l / 2 * b ^ (4 * P) * Y)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h₂ : Real.exp (l / 2) * Real.exp (-(l / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 : ℝ) = Real.exp (l / 2) * Real.exp (-(l / 2)) := h₂.symm
      _ ≤ (Real.exp (l / 2) + 12 * M + K * (1 - g)⁻¹) *
          Real.exp (-(l / 2 * b ^ (4 * P) * Y)) :=
        mul_le_mul (by linarith) h₁ (Real.exp_pos _).le (by positivity)
  set v := b ^ (2 * P) * Y with hv
  have hv4 : b ^ (4 * P) * Y ≤ v := mul_le_mul_of_nonneg_right h42 hY0.le
  have hv1 : 1 ≤ v := hs.trans hv4
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  have hYv : Y ≤ v ^ 2 := by
    have : v ^ 2 = b ^ (4 * P) * Y * Y := by rw [hv, sq]; ring
    rw [this]
    exact le_mul_of_one_le_left hY0.le hs
  set F := Real.exp (-(l / 2 * v)) with hF
  have hF0 : 0 < F := Real.exp_pos _
  have first : 12 * Y * Real.exp (-(l * v)) ≤ 12 * M * F := by
    have h₁ := pay v hv1 2 hB
    rw [Real.rpow_two] at h₁
    calc 12 * Y * Real.exp (-(l * v)) ≤ 12 * v ^ 2 * Real.exp (-(l * v)) := by gcongr
      _ = 12 * (v ^ 2 * Real.exp (-(l * v))) := by ring
      _ ≤ 12 * (M * F) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = _ := by ring
  have term : ∀ j : ℕ, 1600 * Y * (2 + Y * ((4 : ℝ) ^ (P + 1)) ^ j) ^ A *
      Real.exp (-(l * (v * 4 ^ j))) ≤ K * F * g ^ j := by
    intro j
    have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    set W := v * 4 ^ j with hW
    have hvW : v ≤ W := le_mul_of_one_le_right hv0.le h4
    have hW1 : 1 ≤ W := hv1.trans hvW
    have hW0 : 0 < W := zero_lt_one.trans_le hW1
    have h4W : (4 : ℝ) ^ j ≤ W := le_mul_of_one_le_left (by positivity) hv1
    have hYW : Y ≤ W ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact hYv.trans (pow_le_pow_left₀ hv0.le hvW 2)
    have hD : ((4 : ℝ) ^ (P + 1)) ^ j ≤ W ^ (P + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) h4W (by linarith)
    have hS : 2 + Y * ((4 : ℝ) ^ (P + 1)) ^ j ≤ 3 * W ^ (P + 3) := by
      have h₁ : Y * ((4 : ℝ) ^ (P + 1)) ^ j ≤ W ^ (P + 3) := by
        calc Y * ((4 : ℝ) ^ (P + 1)) ^ j ≤ W ^ (2 : ℝ) * W ^ (P + 1) := by gcongr
          _ = W ^ (P + 3) := by rw [← Real.rpow_add hW0]; congr 1; ring
      have h₂ : 1 ≤ W ^ (P + 3) := Real.one_le_rpow hW1 (by linarith)
      linarith
    have hpow : (2 + Y * ((4 : ℝ) ^ (P + 1)) ^ j) ^ A ≤ 3 ^ A * W ^ ((P + 3) * A) := by
      calc (2 + Y * ((4 : ℝ) ^ (P + 1)) ^ j) ^ A ≤ (3 * W ^ (P + 3)) ^ A :=
            Real.rpow_le_rpow (by positivity) hS (by linarith)
        _ = _ := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hW0.le]
    have hexp : Real.exp (-(l / 2 * W)) ≤ F * g ^ j := by
      rw [hF, ← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h₁ : (1 : ℝ) + j ≤ 4 ^ j := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) j
        have e : (1 + 3 : ℝ) = 4 := by norm_num
        rw [e] at this
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h₂ : v + j ≤ W := by
        have := mul_le_mul_of_nonneg_left h₁ hv0.le
        nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      nlinarith
    calc 1600 * Y * (2 + Y * ((4 : ℝ) ^ (P + 1)) ^ j) ^ A * Real.exp (-(l * W)) ≤
          1600 * W ^ (2 : ℝ) * (3 ^ A * W ^ ((P + 3) * A)) * Real.exp (-(l * W)) := by gcongr
      _ = 1600 * 3 ^ A * (W ^ B * Real.exp (-(l * W))) := by
          have : W ^ B = W ^ (2 : ℝ) * W ^ ((P + 3) * A) := by
            rw [← Real.rpow_add hW0]
          rw [this]; ring
      _ ≤ 1600 * 3 ^ A * (M * Real.exp (-(l / 2 * W))) := by
          exact mul_le_mul_of_nonneg_left (pay W hW1 B le_rfl) (by positivity)
      _ ≤ 1600 * 3 ^ A * (M * (F * g ^ j)) := by gcongr
      _ = K * F * g ^ j := by ring
  have geo : ∑ j ∈ range J, g ^ j ≤ (1 - g)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hg0.le hg]
    exact (summable_geometric_of_lt_one hg0.le hg).sum_le_tsum _ fun _ _ => by positivity
  have total : q ≤ (12 * M + K * (1 - g)⁻¹) * F := by
    refine hsum.trans ?_
    have h₁ := Finset.sum_le_sum fun j (_ : j ∈ range J) => term j
    rw [← Finset.mul_sum] at h₁
    have h₂ := mul_le_mul_of_nonneg_left geo (by positivity : 0 ≤ K * F)
    linarith
  refine total.trans (mul_le_mul (by linarith [Real.exp_pos (l / 2)])
    (Real.exp_le_exp.2 (by nlinarith)) hF0.le (by positivity))

end TetrominoDeposition.Mix.PlainSpace
