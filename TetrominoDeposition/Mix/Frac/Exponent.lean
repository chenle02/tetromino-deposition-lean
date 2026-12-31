/-
Le Chen. Proof of `FractionLimits`, step 1: the characteristic exponent of the noise is
continuous in the fraction on [0,1]. Book, Chapter 14, L:power-score, step 1.
-/
module

public import TetrominoDeposition.Mix.FractionLimitTarget
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Filter Set Complex
open scoped Topology

namespace TetrominoDeposition.Mix.Frac

/-- The exponent of the noise at fraction a, per unit of sticky time: a centred Poisson noise with
jumps √a and rate (1-a)/a, and the Gaussian exponent at a = 0. -/
def exponent (a θ : ℝ) : ℂ :=
  if a = 0 then -((θ : ℂ) ^ 2 / 2) else
    ((1 - a) / a : ℝ) * (cexp (((√a * θ : ℝ) : ℂ) * I) - 1 - ((√a * θ : ℝ) : ℂ) * I)

/-- Taylor's formula of order two on the imaginary axis. -/
lemma taylor_two {x : ℝ} (hx : |x| ≤ 1) :
    ‖cexp ((x : ℂ) * I) - 1 - (x : ℂ) * I + (x : ℂ) ^ 2 / 2‖ ≤ |x| ^ 3 := by
  have hn : ‖(x : ℂ) * I‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hn]; exact hx) (n := 3) (by norm_num)
  rw [hn] at h
  have e : (∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ)) =
      1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, I_sq]
    push_cast
    ring
  rw [e] at h
  have h3 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  calc _ = ‖cexp ((x : ℂ) * I) - (1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2)‖ := by congr 1; ring
    _ ≤ _ := h
    _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) h3
    _ = _ := mul_one _

/-- The distance to the Gaussian exponent. -/
lemma exponent_near {a θ : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) (hθ : √a * |θ| ≤ 1) :
    ‖exponent a θ - exponent 0 θ‖ ≤ a * θ ^ 2 / 2 + √a * |θ| ^ 3 := by
  have hx : |√a * θ| ≤ 1 := by rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg a)]
  have t := taylor_two hx
  set R := cexp (((√a * θ : ℝ) : ℂ) * I) - 1 - ((√a * θ : ℝ) : ℂ) * I + ((√a * θ : ℝ) : ℂ) ^ 2 / 2
    with hR
  have hs : ((√a * θ : ℝ) : ℂ) ^ 2 = (a * θ ^ 2 : ℝ) := by
    rw [← ofReal_pow, mul_pow, Real.sq_sqrt h0.le]
  have ha : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  have e : exponent a θ - exponent 0 θ =
      ((a * θ ^ 2 / 2 : ℝ) : ℂ) + ((1 - a) / a : ℝ) * R := by
    rw [exponent, ite_eq_right h0.ne', exponent, ite_eq_left rfl, hR, hs]
    push_cast
    field_simp
    ring
  have hc : 0 ≤ (1 - a) / a := div_nonneg (by linarith) h0.le
  have b : (1 - a) / a * |√a * θ| ^ 3 ≤ √a * |θ| ^ 3 := by
    have h3 : √a ^ 3 = a * √a := by
      calc √a ^ 3 = √a ^ 2 * √a := by ring
        _ = _ := by rw [Real.sq_sqrt h0.le]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg a), mul_pow, h3]
    calc (1 - a) / a * (a * √a * |θ| ^ 3) = (1 - a) * (√a * |θ| ^ 3) := by field_simp
      _ ≤ 1 * (√a * |θ| ^ 3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left t hc).trans b

/-- The exponent is continuous in the fraction on [0,1], the endpoint 0 included. -/
theorem exponent_tendsto {ι : Type*} {l : Filter ι} {a : ι → ℝ} {b : ℝ} (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) (h : Tendsto a l (𝓝 b)) (θ : ℝ) :
    Tendsto (fun i => exponent (a i) θ) l (𝓝 (exponent b θ)) := by
  by_cases hb : b = 0
  · subst hb
    have hs : Tendsto (fun i => √(a i)) l (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h
      rwa [Real.sqrt_zero] at this
    have small : ∀ᶠ i in l, √(a i) * |θ| ≤ 1 := by
      have := hs.mul_const |θ|
      rw [zero_mul] at this
      exact this.eventually_le_const one_pos
    have g : Tendsto (fun i => a i * θ ^ 2 / 2 + √(a i) * |θ| ^ 3) l (𝓝 0) := by
      simpa using ((h.mul_const (θ ^ 2)).div_const 2).add (hs.mul_const (|θ| ^ 3))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ g)
    filter_upwards [small] with i hi
    rcases (h0 i).eq_or_lt with e | p
    · simp [← e]
    · exact exponent_near p (h1 i) hi
  · have ne : ∀ᶠ i in l, a i ≠ 0 := h.eventually_ne hb
    have c : ContinuousAt (fun a : ℝ => (((1 - a) / a : ℝ) : ℂ) *
        (cexp (((√a * θ : ℝ) : ℂ) * I) - 1 - ((√a * θ : ℝ) : ℂ) * I)) b := by
      have : ContinuousAt (fun a : ℝ => (1 - a) / a) b :=
        (continuousAt_const.sub continuousAt_id).div continuousAt_id hb
      refine (continuous_ofReal.continuousAt.comp this).mul (Continuous.continuousAt ?_)
      fun_prop
    rw [exponent, ite_eq_right hb]
    refine (c.tendsto.comp h).congr' ?_
    filter_upwards [ne] with i hi
    rw [exponent, ite_eq_right hi]
    rfl

end TetrominoDeposition.Mix.Frac
