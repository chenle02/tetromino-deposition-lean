/-
Le Chen. L:jar-variance, T:line-variance. Uniform bounds at small and large times. In
Chapter 13, use part (a) to supply the absolute variance floor.
-/
module

public import TetrominoDeposition.LineVariance.LineLowerBound.VarianceTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.LineLowerBound

/-- The factor multiplying the absolute constant in E:every-jar. -/
def factor (p t : ℝ) (k : ℕ) :=
  √p * (t / (√(1+t) * Real.log (2+t) ^ ((k:ℝ)/2)))

variable {p t V t₀ c ε : ℝ} {k : ℕ}

lemma log_floor (ht : 0 ≤ t) : 1/2 ≤ Real.log (2+t) := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2+t by linarith)
  refine le_trans ?_ ((Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)).trans hl)
  norm_num

lemma factor_sq (hp : 0 ≤ p) (ht : 0 ≤ t) (k : ℕ) :
    factor p t k ^ 2 = p * t^2 / ((1+t) * Real.log (2+t) ^ k) := by
  have hl := Real.log_pos (show 1 < 2+t by linarith)
  have he : (Real.log (2+t) ^ ((k:ℝ)/2)) ^ 2 = Real.log (2+t) ^ k := by
    rw [Real.rpow_div_two_eq_sqrt _ hl.le,Real.rpow_natCast,← pow_mul,mul_comm k,
      pow_mul,Real.sq_sqrt hl.le]
  rw [factor,mul_pow,div_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (by positivity),he,
    mul_div_assoc]

lemma factor_linear (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hk : k = 1 ∨ k = 2) :
    factor p t k ≤ 2*t := by
  have hl := log_floor ht
  have hb : 1/4 ≤ Real.log (2+t) ^ k := by
    rcases hk with rfl | rfl
    · rw [pow_one]
      linarith
    · nlinarith
  have hw : 1/4 ≤ (1+t) * Real.log (2+t) ^ k :=
    hb.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  apply le_of_sq_le_sq _ (by positivity)
  rw [factor_sq hp ht,div_le_iff₀ (by linarith)]
  calc
    _ ≤ 1*t^2 := mul_le_mul_of_nonneg_right hp' (sq_nonneg _)
    _ = (2*t)^2 * (1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (sq_nonneg _)

lemma factor_variance (hp : 0 ≤ p) (ht : 0 ≤ t) (k : ℕ) :
    factor p t k ^ 2 ≤ p*t / Real.log (2+t)^k := by
  have hl := Real.log_pos (show 1 < 2+t by linarith)
  rw [factor_sq hp ht,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ p * (t * (1+t)) * Real.log (2+t)^k := by
      have ht' : t^2 ≤ t * (1+t) := by nlinarith
      gcongr
    _ = _ := by ring

/-- Part (a) gives t ≤ 146(1+t)V, including t = 0. -/
lemma log_control (ht : 0 ≤ t) (ha : Real.log (1+t) / 146 ≤ V) :
    t ≤ 146*(1+t)*V := by
  have hp : 0 < 1+t := by positivity
  have hl : t/(1+t) ≤ Real.log (1+t) := by
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos hp)
    field_simp
    ring
  have hm := (div_le_iff₀ hp).mp (show t/(1+t) ≤ 146*V by linarith)
  linarith

lemma absorb_one (ht : 1 ≤ t) (ha : Real.log (1+t) / 146 ≤ V) :
    1 + V ≤ 293*V := by
  have hl := Real.one_sub_inv_le_log_of_pos (show 0 < 1+t by linarith)
  have hi : (1+t)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- The bounded-time, empty-range, and positive-range constants. -/
def constant (c ε t₀ : ℝ) :=
  min (1 / (292 * (1+t₀))) (min (ε / 586) (√(c*ε / 2344)))

lemma constant_pos (hc : 0 < c) (he : 0 < ε) (ht : 0 < t₀) :
    0 < constant c ε t₀ := by
  unfold constant
  positivity

lemma positive_range (hp : 0 ≤ p) (ht : 0 ≤ t) (hv : 0 ≤ V)
    (hc : 0 < c) (he : 0 < ε) (habs : 1 + V ≤ 293*V)
    (hg : c*p / Real.log (2+t)^k * (ε*t) ≤ 8*V*(1+V)) :
    √(c*ε / 2344) * factor p t k ≤ V := by
  apply le_of_sq_le_sq _ hv
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ c*ε / 2344 * (p*t / Real.log (2+t)^k) :=
      mul_le_mul_of_nonneg_left (factor_variance hp ht _) (by positivity)
    _ = c*p / Real.log (2+t)^k * (ε*t) / 2344 := by ring
    _ ≤ (8*V*(293*V)) / 2344 := by
      exact div_le_div_of_nonneg_right (hg.trans
        (mul_le_mul_of_nonneg_left habs (by positivity))) (by norm_num)
    _ = _ := by ring

lemma all_times (hc : 0 < c) (he : 0 < ε) (h0 : 2 ≤ t₀)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : k = 1 ∨ k = 2) (ht : 0 ≤ t)
    (hv : 0 ≤ V) (ha : Real.log (1+t) / 146 ≤ V)
    (hg : t₀ ≤ t → ε*t < 1+V ∨ c*p / Real.log (2+t)^k * (ε*t) ≤ 8*V*(1+V)) :
    constant c ε t₀ * factor p t k ≤ V := by
  have hl := Real.log_pos (show 1 < 2+t by linarith)
  have hf : 0 ≤ factor p t k := by unfold factor; positivity
  have hb := factor_linear hp hp' ht hk
  unfold constant
  rcases le_total t t₀ with hbnd | hlarge
  · have hm := (log_control ht ha).trans
      (show 146*(1+t)*V ≤ 146*(1+t₀)*V by gcongr)
    have ht₀ : 0 < t₀ := by linarith
    refine (mul_le_mul (min_le_left _ _) hb hf (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith
  have habs := absorb_one (by linarith : 1 ≤ t) ha
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hf).trans ?_
  rcases hg hlarge with hz | hpos
  · refine (mul_le_mul (min_le_left _ _) hb hf (by positivity)).trans ?_
    linarith
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hf).trans
      (positive_range hp ht hv hc he habs hpos)

end TetrominoDeposition.LineVariance.LineLowerBound
