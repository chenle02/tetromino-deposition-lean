/-
Le Chen. T:no-spatial-limit, Chapter 12. The supported count centred at the observation time
converges under the bounded product hypothesis alone. Only the transfer to heights needs the
smaller regime.
-/
module

public import TetrominoDeposition.Mix.NoSpatialLimitTarget
public import TetrominoDeposition.Cell.PoissonPair
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import TetrominoDeposition.Mix.Frac.Exponent
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.SpatialLimit

open Cell (fraction fraction_le)

/-- One S count, centred at T τ rather than at its own mean. -/
def supported (α : unitInterval) (T τ : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨(poissonMeasure ((1 - fraction α) * (T * τ))).map
    (fun z : ℕ => ((z : ℝ) - (↑(T * τ) : ℝ)) / √(T : ℝ)),
    (Measure.isProbabilityMeasure_map_iff measurable_from_nat.aemeasurable).mpr inferInstance⟩

private def scaledExp (T θ : ℝ) : ℂ :=
  let x : ℝ := (√T)⁻¹ * θ
  T * (cexp ((x : ℂ) * I) - 1 - (x : ℂ) * I)

/-- The order-three remainder after scaling by T is at most θ² |θ/√T|. -/
private lemma scaledBound (T θ : ℝ) (hT : 0 < T) (hx : |(√T)⁻¹ * θ| ≤ 1) :
    ‖scaledExp T θ - -((θ : ℂ) ^ 2 / 2)‖ ≤ θ ^ 2 * |(√T)⁻¹ * θ| := by
  let x := (√T)⁻¹ * θ
  have hsq : T * x ^ 2 = θ ^ 2 := by
    unfold x
    rw [mul_pow, inv_pow, Real.sq_sqrt hT.le, mul_inv_cancel_left₀ hT.ne']
  have hc : (T : ℂ) * (x : ℂ) ^ 2 = (θ : ℂ) ^ 2 := by exact_mod_cast hsq
  have heq : scaledExp T θ - -((θ : ℂ) ^ 2 / 2) =
      T * (cexp ((x : ℂ) * I) - 1 - (x : ℂ) * I + (x : ℂ) ^ 2 / 2) := by
    change (T : ℂ) * (cexp ((x : ℂ) * I) - 1 - (x : ℂ) * I) - _ = _
    rw [← hc]
    ring
  rw [heq, norm_mul, norm_real, Real.norm_of_nonneg hT.le]
  refine (mul_le_mul_of_nonneg_left (Frac.taylor_two hx) hT.le).trans_eq ?_
  change T * |x| ^ 3 = θ ^ 2 * |x|
  rw [pow_succ, sq_abs, ← mul_assoc, hsq]

private lemma scaledLimit {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (θ : ℝ) :
    Tendsto (fun n => scaledExp (T n) θ) atTop (𝓝 (-((θ : ℂ) ^ 2 / 2))) := by
  have hx : Tendsto (fun n => (√(T n))⁻¹ * θ) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hT)).mul_const θ
  have ha : Tendsto (fun n => |(√(T n))⁻¹ * θ|) atTop (𝓝 0) := by simpa using hx.abs
  have hb : Tendsto (fun n => θ ^ 2 * |(√(T n))⁻¹ * θ|) atTop (𝓝 0) := by
    simpa using ha.const_mul (θ ^ 2)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun n => norm_nonneg _) ?_ hb)
  filter_upwards [hT.eventually (eventually_gt_atTop 0), ha.eventually_le_const one_pos]
    with n hn hn' using scaledBound _ _ hn hn'

/-- The linear term left over from the common centring. -/
private def logChar (a T τ θ : ℝ) : ℂ :=
  (((1 - a) * τ : ℝ) : ℂ) * scaledExp T θ -
    ((a * T * (√T)⁻¹ : ℝ) : ℂ) * τ * θ * I

private lemma characteristic (α : unitInterval) (T τ : ℝ≥0) (θ : ℝ) :
    charFun (supported α T τ : Measure ℝ) θ = cexp (logChar α T τ θ) := by
  let r := (1 - fraction α) * (T * τ)
  let b := (√(T : ℝ))⁻¹
  let c := -(b * (↑(T * τ) : ℝ))
  have hm : (supported α T τ : Measure ℝ) =
      (((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).map (b * ·)).map (· + c) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) measurable_from_nat]
    change (poissonMeasure r).map _ = _
    congr 1
    funext z
    simp only [Function.comp_apply, b, c, div_eq_mul_inv]
    ring
  have hr : (r : ℝ) = (1 - (α : ℝ)) * ((T : ℝ) * τ) := by
    rw [show r = (1 - fraction α) * (T * τ) from rfl, NNReal.coe_mul,
      NNReal.coe_sub (fraction_le α), NNReal.coe_one, NNReal.coe_mul]
    rfl
  rw [hm, charFun_map_add_const, charFun_map_mul, charFun_map_cast_poissonMeasure,
    ← Complex.exp_add, Real.inner_apply, hr]
  congr 1
  simp only [logChar, scaledExp, c, b, NNReal.coe_mul]
  push_cast
  ring

lemma supportedLimit {α : ℕ → unitInterval} {T : ℕ → ℝ≥0} (τ : ℝ≥0)
    (ha : Tendsto (fun n => (α n : ℝ)) atTop (𝓝 0))
    (hT : Tendsto T atTop atTop) (hA : ∃ A : ℝ, ∀ n, (α n : ℝ) * (T n : ℝ) ≤ A) :
    Tendsto (fun n => supported (α n) (T n) τ) atTop
      (𝓝 (⟨gaussianReal 0 τ, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨A, hA⟩ := hA
  have ht := NNReal.tendsto_coe_atTop.mpr hT
  have hs := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
  have hδ : Tendsto (fun n => (α n : ℝ) * (T n : ℝ) * (√(T n : ℝ))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (mul_nonneg (α n).2.1 (T n).coe_nonneg)
      (by positivity)) (fun n => mul_le_mul_of_nonneg_right (hA n) (by positivity)) ?_
    simpa using hs.const_mul A
  have hβ : Tendsto (fun n => (1 - (α n : ℝ)) * (τ : ℝ)) atTop (𝓝 (τ : ℝ)) := by
    simpa using (ha.const_sub 1).mul_const (τ : ℝ)
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ => ?_
  have hmain := ((continuous_ofReal.tendsto _).comp hβ).mul (scaledLimit ht θ)
  have herr := ((((continuous_ofReal.tendsto _).comp hδ).mul_const (τ : ℂ)).mul_const
    (θ : ℂ)).mul_const I
  change Tendsto (fun n => charFun (supported (α n) (T n) τ : Measure ℝ) θ) atTop
    (𝓝 (charFun (gaussianReal 0 τ) θ))
  simp only [characteristic, charFun_gaussianReal]
  refine ((continuous_exp.tendsto _).comp (hmain.sub herr)).trans_eq ?_
  congr 2
  push_cast
  ring

end TetrominoDeposition.Mix.SpatialLimit
