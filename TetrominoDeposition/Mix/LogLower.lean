/-
Le Chen. Statement E: the lower bound of the variance with a logarithmic
loss, at every fraction 0 ≤ α ≤ 1 and every time, from `UniformLog` (F2) and `ExitBand` (F0).
Book, Chapter 14 (C:power-log).
-/
module

public import TetrominoDeposition.Mix.PowerUpper
public import TetrominoDeposition.Mix.LogTarget
public import TetrominoDeposition.Mix.ExitBandTarget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

open Ages

universe v

/-- Jensen's inequality for the first absolute moment. -/
lemma fluct_variance {S : Type*} [MeasurableSpace S] (X : Diagram S) (s : ℝ)
    (hm : MemLp (X.score 0 s 0 0) 2 X.law) :
    X.fluct s 0 ^ 2 ≤ variance (X.score 0 s 0 0) X.law := by
  have hf : MemLp (fun ω => |X.score 0 s 0 0 ω - X.mean s 0|) 2 X.law :=
    (hm.sub (memLp_const _)).abs
  have h0 := variance_nonneg (fun ω => |X.score 0 s 0 0 ω - X.mean s 0|) X.law
  rw [variance_eq_sub hf] at h0
  rw [variance_eq_integral hm.aemeasurable]
  simp only [Pi.pow_apply, sq_abs] at h0
  change (∫ ω, |X.score 0 s 0 0 ω - X.mean s 0| ∂X.law) ^ 2 ≤
    ∫ ω, (X.score 0 s 0 0 ω - X.mean s 0) ^ 2 ∂X.law
  linarith

/-- The variance of the score of age α t is α times the variance of the height. -/
lemma score_variance {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {H : Ω → ℤ → ℝ≥0 → ℕ}
    (hH : FlatSolution X.law X.N X.B H) (t : ℝ≥0) (hm : MemLp (fun ω => (H ω 0 t : ℝ)) 2 X.law) :
    MemLp (X.score 0 (X.α * t) 0 0) 2 X.law ∧
      variance (X.score 0 (X.α * t) 0 0) X.law =
        X.α * variance (fun ω => (H ω 0 t : ℝ)) X.law := by
  have hsq : X.d ^ 2 = X.α := Real.sq_sqrt X.pos.le
  have e := height_score X hH t
  have hc := hm.const_mul X.d
  refine ⟨(memLp_congr_ae e).2 (hc.sub (memLp_const _)), ?_⟩
  rw [variance_congr e, variance_sub_const hc.aestronglyMeasurable, variance_const_mul, hsq]

/-- `ExitBand` without a division by the fraction: the variance is at least t/(1+αt). -/
lemma early_variance (hb : ExitBand.{v}) (α : unitInterval) {Ω : Type v} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : Ω → ℤ → ℝ≥0 → ℕ} {B : Ω → ℤ × ℕ → Bool}
    (hm : MarkedClocks α P N B) {H : Ω → ℤ → ℝ≥0 → ℕ} (hH : FlatSolution P N B H) (t : ℝ≥0) :
    MemLp (fun ω => (H ω 0 t : ℝ)) 2 P ∧
      t / (1 + (α : ℝ) * t) ≤ variance (fun ω => (H ω 0 t : ℝ)) P := by
  obtain ⟨m, h0, h1⟩ := hb α Ω P N B hm H hH t
  refine ⟨m, ?_⟩
  have ha : 0 ≤ (α : ℝ) := α.2.1
  have ht : (0:ℝ) ≤ t := t.coe_nonneg
  rcases ha.eq_or_lt with e | e
  · rw [h0 e.symm, ← e, zero_mul, add_zero, div_one]
  · refine le_trans ?_ (h1 e).1
    have hs : 0 ≤ (α : ℝ) * t := mul_nonneg ha ht
    have hs' : 0 < 1 + (α : ℝ) * t := by linarith
    have h2 : Real.exp (-((α : ℝ) * t)) ≤ 1 / (1 + (α : ℝ) * t) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hs' (by linarith [Real.add_one_le_exp ((α : ℝ) * t)])
    rw [le_div_iff₀ e]
    calc t / (1 + (α : ℝ) * t) * α = 1 - 1 / (1 + (α : ℝ) * t) := by field_simp; ring
      _ ≤ _ := by linarith

/-- **Unit F4, statement E**, from `UniformLog` of F2 and `ExitBand` of F0. For α t below the age of
`UniformLog` the lower bound of `ExitBand` is enough; above it, Jensen and a division by α. -/
theorem lower_of (hl : UniformLog.{v}) (hb : ExitBand.{v}) : LogLower.{v} := by
  obtain ⟨c, s₀, hc, hs₀, h⟩ := hl
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Q := 1 / Real.log 2 + 1 / Real.log 2 ^ 4 with hQ
  have hQ0 : 0 < Q := by positivity
  have hr : 0 < √(1 + s₀) := Real.sqrt_pos.2 (by linarith)
  refine ⟨min (c ^ 2) (1 / (√(1 + s₀) * Q)), lt_min (by positivity) (by positivity), ?_⟩
  intro α Ω _ P _ N B hm H hH t
  obtain ⟨m, hv⟩ := early_variance hb α P hm hH t
  refine ⟨m, ?_⟩
  have ha : 0 ≤ (α : ℝ) := α.2.1
  have ht : (0:ℝ) ≤ t := t.coe_nonneg
  have hs : 0 ≤ (α : ℝ) * t := mul_nonneg ha ht
  have hs1 : 0 < 1 + (α : ℝ) * t := by linarith
  have hq1 : 0 < √(1 + (α : ℝ) * t) := Real.sqrt_pos.2 hs1
  have hL : Real.log 2 ≤ Real.log (2 + (α : ℝ) * t) := Real.log_le_log two_pos (by linarith)
  have hL0 : 0 < Real.log (2 + (α : ℝ) * t) := l2.trans_le hL
  have hg0 : 0 ≤ (α : ℝ) / Real.log (2 + (α : ℝ) * t) + 1 / Real.log (2 + (α : ℝ) * t) ^ 4 := by
    positivity
  rcases le_or_gt s₀ ((α : ℝ) * t) with hlt | hlt
  · have hp : 0 < (α : ℝ) * t := by linarith
    have hα : 0 < (α : ℝ) := by
      rcases ha.eq_or_lt with e | e
      · rw [← e, zero_mul] at hp
        exact absurd hp (lt_irrefl 0)
      · exact e
    let X : Diagram Ω := ⟨α, hα, P, inferInstance, N, B, hm⟩
    obtain ⟨m₂, e₂⟩ := score_variance X hH t m
    have h₁ := pow_le_pow_left₀ (by positivity) (h Ω X (α * t) 0 hlt).1 2
    have h₂ := h₁.trans ((fluct_variance X _ m₂).trans_eq e₂)
    have h₃ : (((α : ℝ) * t) ^ ((1:ℝ)/4)) ^ 2 = √((α : ℝ) * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow]
      norm_num
    rw [mul_pow, mul_pow, h₃, Real.sq_sqrt (show 0 ≤ logGain X.α (α * t) from hg0)] at h₂
    change c ^ 2 * √((α : ℝ) * t) * (α / Real.log (2 + (α : ℝ) * t) +
      1 / Real.log (2 + (α : ℝ) * t) ^ 4) ≤ α * variance (fun ω => (H ω 0 t : ℝ)) P at h₂
    have h₄ : (α : ℝ) * (t / √(1 + (α : ℝ) * t)) ≤ √((α : ℝ) * t) := by
      rw [← mul_div_assoc, div_le_iff₀ hq1]
      calc (α : ℝ) * t = √((α : ℝ) * t) * √((α : ℝ) * t) := (Real.mul_self_sqrt hs).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    refine le_of_mul_le_mul_left (le_trans ?_ h₂) hα
    calc _ = min (c ^ 2) (1 / (√(1 + s₀) * Q)) * ((α : ℝ) * (t / √(1 + (α : ℝ) * t))) *
          (α / Real.log (2 + (α : ℝ) * t) + 1 / Real.log (2 + (α : ℝ) * t) ^ 4) := by ring
      _ ≤ _ := by gcongr; exact min_le_left _ _
  · have h₁ : (α : ℝ) / Real.log (2 + (α : ℝ) * t) + 1 / Real.log (2 + (α : ℝ) * t) ^ 4 ≤ Q := by
      have := α.2.2
      rw [hQ]
      gcongr
    have h₂ : √(1 + (α : ℝ) * t) ≤ √(1 + s₀) := Real.sqrt_le_sqrt (by linarith)
    refine le_trans ?_ hv
    calc _ ≤ 1 / (√(1 + s₀) * Q) * (t / √(1 + (α : ℝ) * t)) * Q := by
          gcongr
          exact min_le_right _ _
      _ = t / √(1 + (α : ℝ) * t) / √(1 + s₀) := by field_simp
      _ ≤ t / √(1 + (α : ℝ) * t) / √(1 + (α : ℝ) * t) := by gcongr
      _ = _ := by rw [div_div, Real.mul_self_sqrt hs1.le]

end TetrominoDeposition.Mix
