/-
Combined absorption for a probability `q` bounded by the sum of a level-type term
`M (2+R)^A exp(-l b^(2P) R^(1-om1))` and a depth-type term `M (2+R)^A exp(-l₂ R)`. On `W ≤ 1`
uses `q ≤ 1`; on `W > 1` uses `x = R^(om - om1)` substitution for the first term and
polynomial absorption in `R` for the second, giving one `C exp(-(c b^(2P) R^(1-om)))`
bound with `C, c` chosen before `b` and `R`.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.DyadicCover

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.SlopeRange

/-- Pure number inequality for the level-type term on `1 < W`. -/
lemma level_expr_absorb {P om om1 A M l : ℝ} (homlt : om < 1)
    (hom1 : 0 < om1) (hsub : om1 < om) (hA : 0 ≤ A) (hM : 0 < M) (hl : 0 < l) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ b R : ℝ, 0 < b → b ≤ 1 → 1 ≤ R →
      1 < b ^ (2 * P) * R ^ (1 - om) →
      M * (2 + R) ^ A * Real.exp (-(l * (b ^ (2 * P) * R ^ (1 - om1)))) ≤
        C * Real.exp (-(c * (b ^ (2 * P) * R ^ (1 - om)))) := by
  have hα : 0 < om - om1 := sub_pos.mpr hsub
  obtain ⟨C', c', hC', hc', habs⟩ := rpow_mul_exp_absorb (C_real := A / (om - om1)) (b' := l) hl
  refine ⟨M * 3 ^ A * C', c', by positivity, hc', ?_⟩
  intro b R hb hb1 hR hWgt
  have hW0 : (0 : ℝ) ≤ b ^ (2 * P) * R ^ (1 - om) := by positivity
  have hx1 : 1 ≤ R ^ (om - om1) := Real.one_le_rpow hR hα.le
  have hx0 : 0 < R ^ (om - om1) := zero_lt_one.trans_le hx1
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hxR : (R ^ (om - om1)) ^ (1 / (om - om1)) = R := by
    rw [← Real.rpow_mul hR0.le]
    rw [show (om - om1) * (1 / (om - om1)) = 1 by field_simp, Real.rpow_one]
  have h2R : 2 + R ≤ 3 * (R ^ (om - om1)) ^ (1 / (om - om1)) := by rw [hxR]; linarith
  have h2RA : (2 + R) ^ A ≤ 3 ^ A * (R ^ (om - om1)) ^ (A / (om - om1)) := by
    calc (2 + R) ^ A ≤ (3 * (R ^ (om - om1)) ^ (1 / (om - om1))) ^ A :=
          Real.rpow_le_rpow (by linarith) h2R hA
      _ = 3 ^ A * (R ^ (om - om1)) ^ (A / (om - om1)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
          congr 2
          ring
  have hexp_eq : l * (b ^ (2 * P) * R ^ (1 - om1)) =
      l * ((b ^ (2 * P) * R ^ (1 - om)) * (R ^ (om - om1))) := by
    have hre : R ^ (1 - om) * R ^ (om - om1) = R ^ (1 - om1) := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    rw [mul_assoc (b ^ (2 * P)) (R ^ (1 - om)) (R ^ (om - om1)), hre]
  have hB0 : 0 ≤ A / (om - om1) := div_nonneg hA hα.le
  set W := b ^ (2 * P) * R ^ (1 - om) with hWdef
  have hxW : R ^ (om - om1) ≤ W * R ^ (om - om1) := le_mul_of_one_le_left hx0.le hWgt.le
  have hstepB : (R ^ (om - om1)) ^ (A / (om - om1)) ≤ (W * R ^ (om - om1)) ^ (A / (om - om1)) :=
    Real.rpow_le_rpow hx0.le hxW hB0
  have hstepA : (W * R ^ (om - om1)) ^ (A / (om - om1)) ≤
      (1 + W * R ^ (om - om1)) ^ (A / (om - om1)) :=
    Real.rpow_le_rpow (by positivity) (by linarith) hB0
  have hxp_le := hstepB.trans hstepA
  have hstep2 := habs (W * R ^ (om - om1)) (by positivity)
  have hyge : W ≤ W * R ^ (om - om1) := le_mul_of_one_le_right (by positivity) hx1
  have hexp_fin : Real.exp (-(c' * (W * R ^ (om - om1)))) ≤ Real.exp (-(c' * W)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hyge hc'.le
    nlinarith
  calc M * (2 + R) ^ A * Real.exp (-(l * (b ^ (2 * P) * R ^ (1 - om1))))
      = M * (2 + R) ^ A * Real.exp (-(l * (W * R ^ (om - om1)))) := by rw [hexp_eq]
    _ ≤ (M * (3 ^ A * (R ^ (om - om1)) ^ (A / (om - om1)))) * Real.exp (-(l * (W * R ^ (om - om1)))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h2RA hM.le
    _ = (M * 3 ^ A) * ((R ^ (om - om1)) ^ (A / (om - om1)) * Real.exp (-(l * (W * R ^ (om - om1))))) := by ring
    _ ≤ (M * 3 ^ A) * ((1 + W * R ^ (om - om1)) ^ (A / (om - om1)) * Real.exp (-(l * (W * R ^ (om - om1))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hxp_le (Real.exp_pos _).le
    _ ≤ (M * 3 ^ A) * (C' * Real.exp (-(c' * (W * R ^ (om - om1))))) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = (M * 3 ^ A * C') * Real.exp (-(c' * (W * R ^ (om - om1)))) := by ring
    _ ≤ (M * 3 ^ A * C') * Real.exp (-(c' * W)) := by
        apply mul_le_mul_of_nonneg_left hexp_fin (by positivity)

/-- Combined absorption for `q ≤ 1` and `q ≤ term₁ + term₂`. Constants `C, c` depend on
the rates and exponents, never on `b` or `R`. -/
theorem total_prob_absorb {P om om1 A M l l₂ : ℝ} (hP : 0 < P) (hom : 0 < om) (homlt : om < 1)
    (hom1 : 0 < om1) (hsub : om1 < om) (hA : 0 ≤ A) (hM : 0 < M) (hl : 0 < l) (hl₂ : 0 < l₂) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ M * (2 + R) ^ A * Real.exp (-(l * (b ^ (2 * P) * R ^ (1 - om1)))) +
          M * (2 + R) ^ A * Real.exp (-(l₂ * R)) →
      q ≤ C * Real.exp (-(c * (b ^ (2 * P) * R ^ (1 - om)))) := by
  obtain ⟨C1, c1, hC1, hc1, h1⟩ := level_expr_absorb (P := P) (om := om) (om1 := om1) homlt hom1 hsub hA hM hl
  obtain ⟨C2, c2, hC2, hc2, h2⟩ := exp_absorb_R (P := P) (B := A) (M := M) (l₂ := l₂) hP hA hM hl₂ hom homlt
  let cmin := min c1 c2
  have hcm : 0 < cmin := lt_min hc1 hc2
  have hE_c : Real.exp cmin ≤ C1 + C2 + Real.exp cmin := by
    have hpos : 0 < C1 + C2 := add_pos hC1 hC2
    linarith
  refine ⟨C1 + C2 + Real.exp cmin, cmin, by positivity, hcm, ?_⟩
  intro b R q hb hb1 hR hq1 hsum
  have hW0 : (0 : ℝ) ≤ b ^ (2 * P) * R ^ (1 - om) := by positivity
  set W := b ^ (2 * P) * R ^ (1 - om) with hWdef
  by_cases hW1 : W ≤ 1
  · have hexp : Real.exp (-(cmin * W)) ≥ Real.exp (-cmin) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod : Real.exp cmin * Real.exp (-cmin) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc q ≤ 1 := hq1
      _ = Real.exp cmin * Real.exp (-cmin) := hprod.symm
      _ ≤ Real.exp cmin * Real.exp (-(cmin * W)) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ ≤ (C1 + C2 + Real.exp cmin) * Real.exp (-(cmin * W)) :=
          mul_le_mul_of_nonneg_right hE_c (Real.exp_pos _).le
  · have hWgt : 1 < W := lt_of_not_ge hW1
    have hWpos : (0 : ℝ) < W := hW0.lt_of_ne (by linarith)
    have hW0' : (0 : ℝ) ≤ W := hW0
    have ht1 : M * (2 + R) ^ A * Real.exp (-(l * (b ^ (2 * P) * R ^ (1 - om1)))) ≤
        C1 * Real.exp (-(cmin * W)) := by
      have he : Real.exp (-(c1 * W)) ≤ Real.exp (-(cmin * W)) := by
        apply Real.exp_le_exp.mpr
        have hcmc : cmin ≤ c1 := min_le_left _ _
        nlinarith [mul_le_mul_of_nonneg_right hcmc hW0']
      exact (h1 b R hb hb1 hR hWgt).trans (mul_le_mul_of_nonneg_left he hC1.le)
    have ht2 : M * (2 + R) ^ A * Real.exp (-(l₂ * R)) ≤ C2 * Real.exp (-(cmin * W)) := by
      have he : Real.exp (-(c2 * W)) ≤ Real.exp (-(cmin * W)) := by
        apply Real.exp_le_exp.mpr
        have hcmc : cmin ≤ c2 := min_le_right _ _
        nlinarith [mul_le_mul_of_nonneg_right hcmc hW0']
      have hbase := h2 b R (M * (2 + R) ^ A * Real.exp (-(l₂ * R))) hb hb1 hR le_rfl
      exact hbase.trans (mul_le_mul_of_nonneg_left he hC2.le)
    have htot := hsum.trans (add_le_add ht1 ht2)
    refine htot.trans ?_
    calc C1 * Real.exp (-(cmin * W)) + C2 * Real.exp (-(cmin * W))
        = (C1 + C2) * Real.exp (-(cmin * W)) := by ring
      _ ≤ (C1 + C2 + Real.exp cmin) * Real.exp (-(cmin * W)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hpos : (0 : ℝ) < Real.exp cmin := Real.exp_pos _
          linarith

end TetrominoDeposition.Mix.SlopeRange
