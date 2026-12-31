/-
Le Chen. Polynomial counts and exponential error allowances. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

/-- A common polynomial upper bound on the two grid counts. -/
def budget (J : ℝ) := J+5

def loss (J : ℝ) := 2 * budget J + 2

variable {J M c A D : ℝ}

lemma budget_ge (hJ : 1 ≤ J) : (2:ℝ) ≤ budget J := by
  unfold budget
  linarith

lemma loss_ge (hJ : 1 ≤ J) : 1 ≤ loss J := by
  unfold loss
  linarith only [budget_ge hJ]

lemma budget_loss (hM : 3 ≤ M) (hc : c < 1) (J : ℝ) :
    2 * (M^(budget J))^2 * M^(-loss J) ≤ M^(-c) := by
  have hM₁ : 1 ≤ M := by linarith
  have hM' := zero_lt_one.trans_le hM₁
  rw [mul_assoc,← Real.rpow_two,← Real.rpow_mul hM'.le,← Real.rpow_add hM',
    show budget J*2 + -loss J = -2 by unfold loss; ring]
  refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ M by linarith)
    (Real.rpow_nonneg hM'.le (-2))) ?_
  nth_rw 1 [← Real.rpow_one M]
  rw [← Real.rpow_add hM']
  exact Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith)

lemma exp_allowance (hc : 0 < c) (hA : 1 ≤ A) (hD : 0 < D) (k : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ y : ℝ, M^c ≤ D*y → k * Real.exp (-y) ≤ M^(-A) := by
  have hp : 0 < D*(A+1) := mul_pos hD (by linarith)
  have hh := (isLittleO_log_rpow_atTop hc).bound (one_div_pos.mpr hp)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop k,hh] with M hM hk hh
  have hM' := zero_lt_one.trans_le hM
  intro y hy
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hM),
    abs_of_nonneg (Real.rpow_nonneg hM'.le c),one_div,le_inv_mul_iff₀ hp] at hh
  have h := hh.trans hy
  rw [mul_assoc] at h
  have ht := le_of_mul_le_mul_left h hD
  refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans ?_
  rw [Real.rpow_def_of_pos hM' (-A)]
  calc
    _ = Real.exp (Real.log M + -y) := by rw [Real.exp_add, Real.exp_log hM']
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [ht])

end TetrominoDeposition.Shells.Diameter
