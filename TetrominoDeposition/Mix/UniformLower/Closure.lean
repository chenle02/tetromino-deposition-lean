/-
Le Chen. T:uniform-lower, proved at every fraction in [0,1] and at every universe. The first
three displays follow from Clauses 1, 2 and 5 of T:mix-order; the last one is in
`UniformLower.Space`.
-/
module

public import TetrominoDeposition.Mix.UniformLowerTarget
public import TetrominoDeposition.Mix.UniformLower.Space
public import TetrominoDeposition.Mix.MixOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

universe u

namespace UniformLowerProof

/-- The power 1/2 is weaker than the power 1/3. -/
lemma root_le {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) : x / √y ≤ x * y ^ (-(1 / 3) : ℝ) := by
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (zero_le_one.trans hy)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)) hx

lemma root_scale {c c' x y : ℝ} (hc : 0 ≤ c) (h : c ≤ c') (hx : 0 ≤ x) (hy : 1 ≤ y) :
    c * (x / √y) ≤ c' * (x * y ^ (-(1 / 3) : ℝ)) :=
  mul_le_mul h (root_le hx hy) (by positivity) (hc.trans h)

/-- The bound for two sites at every fraction, zero included, with one constant. -/
theorem lower_space : ∃ b : ℝ, 0 < b ∧ ∀ c : ℝ, 0 < c → c ≤ b → LowerSpace.{u} c 2 := by
  obtain ⟨a, h, ha, hh, H⟩ := space_positive.{u}
  refine ⟨min (a / 2) h, by positivity, fun c hc hb α S _ P _ G hG s hs r hr k => ?_⟩
  have D : 0 ≤ scoreSpread P G s := integral_nonneg fun _ => abs_nonneg _
  rw [le_div_iff₀ (by positivity)] at k
  have hq := Real.sqrt_nonneg (r : ℝ)
  have hs0 := s.coe_nonneg
  refine (mul_le_mul_of_nonneg_right (hb.trans (min_le_right _ _)) hq).trans ?_
  have k' : (r : ℝ) * (1 + scoreSpread P G s) ^ 2 ≤ a / 2 * s :=
    k.trans (mul_le_mul_of_nonneg_right (hb.trans (min_le_left _ _)) hs0)
  rcases (α.2.1 : (0 : ℝ) ≤ α).eq_or_lt with h0 | h0
  · obtain rfl : α = 0 := Subtype.ext h0.symm
    exact space_zero ha H S P G hG s hs r hr k'
  · exact H α h0 S P G hG s hs r hr (by nlinarith)

end UniformLowerProof

open UniformLowerProof

/-- **T:uniform-lower.** -/
theorem uniformLower : UniformLower.{u} := by
  obtain ⟨-, c₁, _, s₁, _, hc₁, -, hs₁, -, k1, k2, -, -, k5, -⟩ := mixOrder.{u}
  obtain ⟨b, hb, sp⟩ := lower_space.{u}
  have hc : 0 < min c₁ b := lt_min hc₁ hb
  refine ⟨min c₁ b, hc, ?_, ?_, max s₁ 2, ?_, ?_⟩
  · intro α S _ P _ N B hm H hH t
    exact (root_scale hc.le (min_le_left _ _) t.coe_nonneg
      (le_add_of_nonneg_right (mul_nonneg α.2.1 t.coe_nonneg))).trans
        (k1 α S P N B hm H hH t).2.1
  · intro α S _ P _ G hG s
    exact (root_scale hc.le (min_le_left _ _) s.coe_nonneg
      (le_add_of_nonneg_right s.coe_nonneg)).trans
        (k2 α S P _ (score_of_field hG 0) s).2.1
  · intro α S _ P _ G hG s hs
    obtain ⟨g, -, k⟩ := k5 α
    have h1 : 1 ≤ (s : ℝ) := hs₁.trans ((le_max_left _ _).trans hs)
    refine le_trans ?_ (k S P _ (score_of_field hG 0) s ((le_max_left _ _).trans hs)).2.1
    exact mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
      (by positivity) hc₁.le
  · intro α S _ P _ G hG s hs
    exact sp _ hc (min_le_right _ _) α S P G hG s ((le_max_right _ _).trans hs)

end TetrominoDeposition.Mix
