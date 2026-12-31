/-
Le Chen. Exponential bounds for sums of steps with a positive mean. Book, Chapter 15: a step
with mean bounded below and a bounded exponential moment of its absolute value has a negative
exponential moment strictly below one at a small fixed argument; Markov's inequality.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace TetrominoDeposition.Cell.TwoProfiles

/-- e^{-x} ≤ 6/x³ for x > 0. -/
lemma exp_neg_le_cube {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 6 / x ^ 3 := by
  have h := pow_div_factorial_le_exp x hx.le 3
  norm_num [Nat.factorial] at h
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos x) (by positivity)]
  linarith

/-- A bound for e^{-l y} valid for all y, once l ≤ a/2. -/
lemma neg_exp_pointwise {a l y : ℝ} (ha : 0 < a) (hl : 0 < l) (hla : l ≤ a / 2) :
    exp (-(l * y)) ≤ 1 - l * y + l ^ 2 * y ^ 2 + 48 * l ^ 3 / a ^ 3 * exp (a * |y|) := by
  have hq : 0 ≤ 1 - l * y + l ^ 2 * y ^ 2 := by nlinarith [sq_nonneg (l * y - 1 / 2)]
  have hK : 0 ≤ 48 * l ^ 3 / a ^ 3 * exp (a * |y|) := by positivity
  rcases le_or_gt |l * y| 1 with h | h
  · have := abs_exp_sub_one_sub_id_le (x := -(l * y)) (by rwa [abs_neg])
    have h2 := (abs_le.mp this).2
    nlinarith
  · have hly : |l * y| = l * |y| := by rw [abs_mul, abs_of_pos hl]
    have hy : 1 / l < |y| := by rw [div_lt_iff₀ hl]; linarith
    set x := a / (2 * l) with hx
    have hxpos : 0 < x := by positivity
    have hxy : x ≤ (a - l) * |y| := by
      have h1 : a / 2 ≤ a - l := by linarith
      have h2 : x = (a / 2) * (1 / l) := by rw [hx]; field_simp
      rw [h2]
      exact mul_le_mul h1 hy.le (by positivity) (by linarith)
    have he : exp (-((a - l) * |y|)) ≤ 48 * l ^ 3 / a ^ 3 := by
      calc exp (-((a - l) * |y|)) ≤ exp (-x) := exp_le_exp.mpr (by linarith)
        _ ≤ 6 / x ^ 3 := exp_neg_le_cube hxpos
        _ = 48 * l ^ 3 / a ^ 3 := by rw [hx]; field_simp; ring
    have hsplit : exp (l * |y|) = exp (a * |y|) * exp (-((a - l) * |y|)) := by
      rw [← exp_add]; congr 1; ring
    have h1 : exp (-(l * y)) ≤ exp (l * |y|) :=
      exp_le_exp.mpr (by rw [← hly]; exact neg_le_abs _)
    have h2 : exp (l * |y|) ≤ 48 * l ^ 3 / a ^ 3 * exp (a * |y|) := by
      rw [hsplit, mul_comm (48 * l ^ 3 / a ^ 3)]
      exact mul_le_mul_of_nonneg_left he (exp_pos _).le
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- y² ≤ (2/a²) e^{a|y|}. -/
lemma sq_le_exp {a y : ℝ} (ha : 0 < a) : y ^ 2 ≤ 2 / a ^ 2 * exp (a * |y|) := by
  have h := pow_div_factorial_le_exp (a * |y|) (mul_nonneg ha.le (abs_nonneg y)) 2
  norm_num [Nat.factorial] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : (a * |y|) ^ 2 = a ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith

/-- One step: mean at least c > 0 and E e^{a|Y|} ≤ C give E e^{-lY} ≤ 1 − lc/2
for every 0 < l ≤ min(a/2, c a²/(52 C)). -/
lemma neg_exp_moment {Y : Ω → ℝ} {a c C l : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hY : Integrable Y P) (hm : c ≤ ∫ ω, Y ω ∂P)
    (hE : Integrable (fun ω => exp (a * |Y ω|)) P) (hEC : (∫ ω, exp (a * |Y ω|) ∂P) ≤ C)
    (hl : 0 < l) (hla : l ≤ a / 2) (hlc : l ≤ c * a ^ 2 / (52 * C)) :
    Integrable (fun ω => exp (-(l * Y ω))) P ∧
      (∫ ω, exp (-(l * Y ω)) ∂P) ≤ 1 - l * c / 2 := by
  have hexp : Integrable (fun ω => exp (-(l * Y ω))) P := by
    refine hE.mono' ((hY.aemeasurable.const_mul l).neg.exp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (by
      have h1 : -(l * Y ω) ≤ l * |Y ω| := by
        have := neg_le_abs (l * Y ω)
        rwa [abs_mul, abs_of_pos hl] at this
      have h2 : l * |Y ω| ≤ a * |Y ω| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith)
  have hsq : Integrable (fun ω => Y ω ^ 2) P := by
    refine (hE.const_mul (2 / a ^ 2)).mono' (hY.aemeasurable.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_exp ha
  have hsqC : (∫ ω, Y ω ^ 2 ∂P) ≤ 2 / a ^ 2 * C := by
    calc (∫ ω, Y ω ^ 2 ∂P) ≤ ∫ ω, 2 / a ^ 2 * exp (a * |Y ω|) ∂P :=
          integral_mono hsq (hE.const_mul _) fun ω => sq_le_exp ha
      _ = 2 / a ^ 2 * ∫ ω, exp (a * |Y ω|) ∂P := integral_const_mul _ _
      _ ≤ 2 / a ^ 2 * C := mul_le_mul_of_nonneg_left hEC (by positivity)
  set K := 48 * l ^ 3 / a ^ 3 with hK
  have i1 : Integrable (fun ω => 1 - l * Y ω) P := (integrable_const 1).sub (hY.const_mul l)
  have i2 : Integrable (fun ω => l ^ 2 * Y ω ^ 2) P := hsq.const_mul _
  have i3 : Integrable (fun ω => K * exp (a * |Y ω|)) P := hE.const_mul K
  have i12 : Integrable (fun ω => 1 - l * Y ω + l ^ 2 * Y ω ^ 2) P := i1.add i2
  have hR : Integrable (fun ω => 1 - l * Y ω + l ^ 2 * Y ω ^ 2 + K * exp (a * |Y ω|)) P :=
    i12.add i3
  refine ⟨hexp, ?_⟩
  have h1 := integral_mono hexp hR fun ω => neg_exp_pointwise (y := Y ω) ha hl hla
  have e0 : (∫ ω, (1 - l * Y ω + l ^ 2 * Y ω ^ 2 + K * exp (a * |Y ω|)) ∂P) =
      1 - l * (∫ ω, Y ω ∂P) + l ^ 2 * (∫ ω, Y ω ^ 2 ∂P) + K * ∫ ω, exp (a * |Y ω|) ∂P := by
    rw [integral_add i12 i3, integral_add i1 i2,
      integral_sub (integrable_const 1) (hY.const_mul l), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [e0] at h1
  have hKC : K * (∫ ω, exp (a * |Y ω|) ∂P) ≤ K * C := mul_le_mul_of_nonneg_left hEC (by positivity)
  have hla' : l / a ≤ 1 / 2 := by rw [div_le_iff₀ ha]; linarith
  have hK2 : K * C ≤ 24 * l ^ 2 / a ^ 2 * C := by
    rw [hK]
    have : 48 * l ^ 3 / a ^ 3 = 48 * (l / a) * (l ^ 2 / a ^ 2) := by field_simp
    rw [this]
    have h48 : 48 * (l / a) ≤ 24 := by linarith
    have hp : 0 ≤ l ^ 2 / a ^ 2 * C := by positivity
    calc 48 * (l / a) * (l ^ 2 / a ^ 2) * C = 48 * (l / a) * (l ^ 2 / a ^ 2 * C) := by ring
      _ ≤ 24 * (l ^ 2 / a ^ 2 * C) := mul_le_mul_of_nonneg_right h48 hp
      _ = 24 * l ^ 2 / a ^ 2 * C := by ring
  have hsq2 : l ^ 2 * (∫ ω, Y ω ^ 2 ∂P) ≤ l ^ 2 * (2 / a ^ 2 * C) :=
    mul_le_mul_of_nonneg_left hsqC (by positivity)
  have hlast : 26 * l ^ 2 / a ^ 2 * C ≤ l * c / 2 := by
    have h := mul_le_mul_of_nonneg_left hlc (show 0 ≤ 26 * l * C / a ^ 2 by positivity)
    have e1 : 26 * l * C / a ^ 2 * l = 26 * l ^ 2 / a ^ 2 * C := by ring
    have e2 : 26 * l * C / a ^ 2 * (c * a ^ 2 / (52 * C)) = l * c / 2 := by field_simp; ring
    linarith
  have hlm : l * c ≤ l * ∫ ω, Y ω ∂P := mul_le_mul_of_nonneg_left hm hl.le
  have e3 : l ^ 2 * (2 / a ^ 2 * C) + 24 * l ^ 2 / a ^ 2 * C = 26 * l ^ 2 / a ^ 2 * C := by ring
  linarith

/-- Markov for a sum required to stay positive. -/
lemma prob_nonpos_le {S : Ω → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hi : Integrable (fun ω => exp (-(l * S ω))) P) :
    P.real {ω | S ω ≤ 0} ≤ ∫ ω, exp (-(l * S ω)) ∂P := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (exp_pos (-(l * S ω))).le) hi 1
  rw [one_mul] at h
  refine le_trans (measureReal_mono (fun ω (hω : S ω ≤ 0) => ?_)) h
  show 1 ≤ exp (-(l * S ω))
  exact one_le_exp (by nlinarith)

/-- Markov for an upper tail. -/
lemma prob_ge_le {X : Ω → ℝ} {c K : ℝ} (hc : 0 ≤ c)
    (hi : Integrable (fun ω => exp (c * X ω)) P) :
    P.real {ω | K ≤ X ω} ≤ exp (-(c * K)) * ∫ ω, exp (c * X ω) ∂P := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (exp_pos (c * X ω)).le) hi (exp (c * K))
  have hs : P.real {ω | K ≤ X ω} ≤ P.real {ω | exp (c * K) ≤ exp (c * X ω)} :=
    measureReal_mono fun ω (hω : K ≤ X ω) =>
      show exp (c * K) ≤ exp (c * X ω) from exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hc)
  rw [exp_neg]
  have hpos := exp_pos (c * K)
  calc P.real {ω | K ≤ X ω} ≤ (exp (c * K))⁻¹ * (exp (c * K) *
        P.real {ω | exp (c * K) ≤ exp (c * X ω)}) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]; exact hs
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

end TetrominoDeposition.Cell.TwoProfiles
