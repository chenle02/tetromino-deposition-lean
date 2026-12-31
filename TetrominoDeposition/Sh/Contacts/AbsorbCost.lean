/-
Le Chen. T:sh-order. The growing input of the preceding moment. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.FixedCountClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts.Absorb

/-- The rescaled preceding moment fits a power p when
(1+ρ)(1−η₀) ≤ p. The factor 1+ρ also controls the constant factor K. -/
lemma previous_cost {K K₀ ρ η₀ p δ : ℝ}
    (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀) (hρ : 0 < ρ) (hη₀ : η₀ < 1) (hp : 0 < p)
    (hδ : δ ≤ p) (hgap : (1 + ρ) * (1 - η₀) ≤ p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (G : ℝ → ℝ≥0∞),
      (∀ y, 1 ≤ y → G y ≤ ENNReal.ofReal (K₀ * Real.exp (K₀ * y ^ (1 - η₀)))) →
      ∀ x : ℝ, 1 ≤ x →
        ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x^δ)) * G (K * x ^ (1 + ρ)) ≤
          ENNReal.ofReal (L * Real.exp (L * x^p)) := by
  obtain ⟨L, hL, hc⟩ := Cell.FixedCount.good_cost hK hK hK₀ hp hδ
  refine ⟨max 1 L, le_max_left _ _, fun G hG x hx => ?_⟩
  have hx0 := zero_le_one.trans hx
  have hp' : 1 - η₀ ≤ p := le_trans
    (le_mul_of_one_le_left (sub_nonneg.mpr hη₀.le) (by linarith : 1 ≤ 1 + ρ)) hgap
  have hy := one_le_mul_of_one_le_of_one_le hK
    (Real.one_le_rpow hx (by linarith : 0 ≤ 1 + ρ))
  have hs : (K * x ^ (1 + ρ)) ^ (1 - η₀) ≤ (K * x) ^ p := by
    rw [Real.mul_rpow (zero_le_one.trans hK) (by positivity),
      Real.mul_rpow (zero_le_one.trans hK) hx0, ← Real.rpow_mul hx0]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK hp')
      (Real.rpow_le_rpow_of_exponent_le hx hgap) (by positivity) (by positivity)
  have hv : G (K * x ^ (1 + ρ)) ≤ ENNReal.ofReal (K₀ * Real.exp (K₀ * (K*x)^p)) :=
    (hG _ hy).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hK₀)))
      (zero_le_one.trans hK₀)))
  have hG1 : G (K * x ^ (1 + ρ)) ≤ 1 + G (K * x ^ (1 + ρ)) :=
    le_add_of_nonneg_left bot_le
  refine (mul_le_mul_right hG1 _).trans ((hc x _ hx hv).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul (le_max_right _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (Real.exp_nonneg _) (zero_le_one.trans (le_max_left _ _))

end TetrominoDeposition.Sh.Contacts.Absorb
