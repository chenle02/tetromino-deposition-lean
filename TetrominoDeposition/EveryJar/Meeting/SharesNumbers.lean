/-
Le Chen. T:line-variance (c), L:jar-meeting. Book, Chapter 13.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.EveryJar.Meeting

def gainRate : ℝ := 8 * 384 * 8192

/-- A is the absolute prefactor from the frequent-time estimate. -/
def coeff (A : ℝ) : ℝ := 2 * (4*A + 192*gainRate^2 + 5 + gainRate)

lemma coeff_pos {A : ℝ} (ha : 0 < A) : 0 < coeff A := by
  unfold coeff gainRate
  positivity

private lemma exp_cost {t : ℝ} (ht : 0 < t) : Real.exp (-t/4) ≤ 4/t := by
  rw [neg_div, Real.exp_neg, inv_eq_one_div]
  refine (one_div_le_one_div_of_le (show 0 < t/4 by positivity)
    (show t/4 ≤ Real.exp (t/4) by linarith [Real.add_one_le_exp (t/4)])).trans_eq ?_
  rw [one_div, inv_div]

/-- If the proposed rate exceeds one, the spatial term alone pays for
the probability. Otherwise choose that rate and absorb the five costs. -/
lemma absorb {A t d B η p : ℝ} (hA : 0 < A) (ht : 2 ≤ t) (hd : 1 ≤ d)
    (hb : 0 ≤ B) (he : 0 ≤ η) (h1 : p ≤ 1)
    (h : ∀ δ : unitInterval, (δ:ℝ) * t = gainRate * (1+B) →
      3/4 * p ≤ A * Real.exp (-t/4) + (d * (192 * (δ:ℝ)^2 * t) + (η + 4*η))) :
    p ≤ coeff A * (η + d*(1+B)^2/t) := by
  have ht' : 0 < t := by linarith
  have hg : 0 < gainRate := by unfold gainRate; positivity
  have hB : 1+B ≤ d*(1+B)^2 :=
    le_trans (by nlinarith : 1+B ≤ (1+B)^2) (le_mul_of_one_le_left (sq_nonneg _) hd)
  let x := d*(1+B)^2/t
  have hx : 1/t ≤ x := div_le_div_of_nonneg_right (by linarith) ht'.le
  have hx₀ : 0 ≤ x := (by positivity : 0 ≤ 1/t).trans hx
  change p ≤ coeff A * (η+x)
  by_cases hs : gainRate*(1+B)/t ≤ 1
  · let δ : unitInterval := ⟨gainRate*(1+B)/t, by positivity, hs⟩
    have hh := h δ (div_mul_cancel₀ _ ht'.ne')
    have hw : d * (192 * (δ:ℝ)^2 * t) = 192*gainRate^2*x := by
      change d * (192 * (gainRate*(1+B)/t)^2 * t) = 192*gainRate^2*(d*(1+B)^2/t)
      field_simp
    have hu : A * Real.exp (-t/4) ≤ 4*A*x := by
      have hu' : Real.exp (-t/4) ≤ 4*x := by
        refine (exp_cost ht').trans ?_
        rw [show (4:ℝ)/t = 4*(1/t) by ring]
        exact mul_le_mul_of_nonneg_left hx (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left hu' hA.le]
    rw [hw] at hh
    unfold coeff
    linarith only [hh, hu, hx₀, he, mul_nonneg hA.le he, mul_nonneg hA.le hx₀,
      mul_nonneg (sq_nonneg gainRate) he, mul_nonneg (sq_nonneg gainRate) hx₀,
      mul_nonneg hg.le he, mul_nonneg hg.le hx₀]
  · have hr : gainRate ≤ coeff A := by
      unfold coeff
      linarith [sq_nonneg gainRate]
    refine h1.trans ((le_of_not_ge hs).trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul hr ((div_le_div_of_nonneg_right hB ht'.le).trans
      (le_add_of_nonneg_left he)) (by positivity) (coeff_pos hA).le

end TetrominoDeposition.EveryJar.Meeting
