/-
Le Chen. T:sh-order. The polynomial cost of the marks, including the end
allowance. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.AbsorbScale

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts.Absorb

/-- One constant for the number of prices, allowances, times and slab choices. -/
def markBudget (k : ℕ) (A K₀ P : ℝ) : ℝ :=
  max 2 (max (190 * ((k : ℝ) + 1) * K₀ * A^2) (3 * P + 2))

lemma markBudget_one (k : ℕ) (A K₀ P : ℝ) : 1 ≤ markBudget k A K₀ P :=
  le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)

/-- L is the number of positive integer allowances. K₀ times R² counts
the possible redraws. The powers 3P and 2 pay for the three factors of
R and the two factors linear in the maximum allowance, respectively. -/
lemma charge_budget {k L ℓ : ℕ} {A K₀ P R h K b : ℝ} {B : ℝ≥0∞} {I : ℝ → ℝ}
    (hh : 1 ≤ h) (hA : 1 ≤ A) (hR : 0 ≤ R) (hRP : R ≤ h^P)
    (hL : (L : ℝ) ≤ 9 * A * h) (hK₀ : 1 ≤ K₀) (hI : 0 ≤ (ℓ : ℝ) * I b)
    (hB : B ≤ ENNReal.ofReal (K₀ * R^2 * Real.exp (1.2 * ℓ * I b)))
    (hK : markBudget k A K₀ P ≤ K) :
    (↑(k+1) : ℝ≥0∞) * B * ENNReal.ofReal ((2 * (L : ℝ) + 1) * R * (1 + L)) ≤
      ENNReal.ofReal (K * (1 + h)^K * Real.exp (K * ℓ * I b)) := by
  obtain ⟨h2,hpoly,hpow⟩ := (show 2 ≤ K ∧ 190 * ((k : ℝ) + 1) * K₀ * A^2 ≤ K ∧
      3 * P + 2 ≤ K by simpa only [markBudget,max_le_iff] using hK)
  have hh₀ := zero_lt_one.trans_le hh
  have hK' : 0 ≤ K := by linarith only [h2]
  have hAh := one_le_mul_of_one_le_of_one_le hA hh
  have h₁ : 2 * (L : ℝ) + 1 ≤ 19 * A * h := by linarith only [hAh,hL]
  have h₂ : 1 + (L : ℝ) ≤ 10 * A * h := by linarith only [hAh,hL]
  have h₃ : (h^P)^3 * h^2 ≤ (1 + h)^K := by
    calc
      _ = h^(3 * P + 2) := by
        rw [show 3 * P + 2 = ((P + P) + P) + (1 + 1) by ring,
          Real.rpow_add hh₀, Real.rpow_add hh₀, Real.rpow_add hh₀, Real.rpow_add hh₀,
          Real.rpow_one]
        ring
      _ ≤ h^K := Real.rpow_le_rpow_of_exponent_le hh hpow
      _ ≤ _ := Real.rpow_le_rpow hh₀.le (by linarith) hK'
  have h₄ : Real.exp (1.2 * ℓ * I b) ≤ Real.exp (K * ℓ * I b) := by
    rw [Real.exp_le_exp, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h2]) hI
  refine (mul_le_mul_left (mul_le_mul_right hB _) _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((k : ℝ) + 1) * (K₀ * (h^P)^2 * Real.exp (1.2 * ℓ * I b)) *
        ((19 * A * h) * h^P * (10 * A * h)) := by gcongr
    _ = (190 * ((k : ℝ) + 1) * K₀ * A^2) * ((h^P)^3 * h^2) *
        Real.exp (1.2 * ℓ * I b) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hpoly h₃ (by positivity) hK') h₄
      (Real.exp_nonneg _) (by positivity)

end TetrominoDeposition.Sh.Contacts.Absorb
