/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PeriodPowers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma period_window_factor (hP : P.Valid) (he : P.δ+P.ε ≤ P.τ)
    (hR : 1 ≤ R) (hb : R^P.τ ≤ 2) (hx : 0 < x)
    (hl : 1 ≤ R*x) :
    x^((1:ℝ)/2)/2 ≤ x^((1:ℝ)/2+P.δ+P.ε) ∧
    x^((1:ℝ)/2-P.δ) ≤ 2*x^((1:ℝ)/2) := by
  have hr := zero_lt_one.trans_le hR
  have hpow (y : ℝ) (hy : 0 < y) (hy' : y ≤ P.τ) : 1 ≤ 2*x^y := by
    have h₁ := (Real.rpow_le_rpow_of_exponent_le hR hy').trans hb
    have h₂ := Real.one_le_rpow hl hy.le
    rw [Real.mul_rpow hr.le hx.le] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hx.le _))
  rw [add_assoc,Real.rpow_add hx,Real.rpow_sub hx]
  have h := (Real.rpow_pos_of_pos hx ((1:ℝ)/2)).le
  have hd := hP.hδ
  have hε := hP.hε
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hpow _ (by positivity) he) h]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (hpow _ hd (by linarith)) h]

lemma flip_half (hx : 0 < x) (hy : 0 < y)
    (h₁ : x^((1:ℝ)/2)/2 ≤ y) (h₂ : y ≤ 2*x^((1:ℝ)/2)) :
    (x⁻¹)^((1:ℝ)/2)/2 ≤ y⁻¹ ∧ y⁻¹ ≤ 2*(x⁻¹)^((1:ℝ)/2) := by
  rw [Real.inv_rpow hx.le]
  constructor
  · field_simp
    linarith
  field_simp
  linarith

end Chord

end TetrominoDeposition.Cell
