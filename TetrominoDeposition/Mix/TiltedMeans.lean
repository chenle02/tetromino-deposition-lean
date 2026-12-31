/-
Le Chen. Towards L:mix-tilt: the mean of the tilted score per interval.
It is bounded, changes little with the tilt, is a level that the score rarely exceeds, and
lies below the gain of the speed, which is its limit. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedOver
import TetrominoDeposition.Mix.TiltedTail
import TetrominoDeposition.Ages.SpeedInputSpread
import TetrominoDeposition.Ages.ScoreSupplyVelocity
import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Mix.TiltedMean

open Ages (Diagram)
open Graphical Cell

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The mean of the score with tilt v / A over m intervals of length r, less m r g, in units of
m A. -/
def flatMean (m r A v : ℝ) : ℝ :=
  (∫ ω, (X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0) ∂X.law) / (m * A)

lemma centred_int (t w : ℝ) :
    Integrable (fun ω => X.score 0 t w 0 ω - t * X.speed 0) X.law := by
  have := X.prob
  exact (Ages.SpeedInputProof.score_int X 0 t w 0).sub (integrable_const _)

lemma centred_mean (t w : ℝ) :
    ∫ ω, (X.score 0 t w 0 ω - t * X.speed 0) ∂X.law = X.mean t w - t * X.speed 0 := by
  have := X.prob
  rw [integral_sub (Ages.SpeedInputProof.score_int X 0 t w 0) (integrable_const _), integral_const,
    probReal_univ, one_smul]
  rfl

lemma abs_fourth {a M : ℝ} (hM : 0 < M) : |a| ≤ M + a ^ 4 / M ^ 3 := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  have e : a ^ 4 = |a| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [e]
  have hb := abs_nonneg a
  rcases le_total |a| M with h | h
  · have h₁ : (|a| - M) * M ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h₂ : 0 ≤ |a| ^ 4 := by positivity
    linarith
  · calc (|a| - M) * M ^ 3 ≤ |a| * |a| ^ 3 := by gcongr; linarith
      _ = _ := by ring

variable {X}

lemma flatMean_bound {m r A v H : ℝ} (hM : 0 < m * A)
    (hi : Integrable (fun ω => (X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0) ^ 4) X.law)
    (hH : ∫ ω, (X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0) ^ 4 ∂X.law ≤ H * (m * A) ^ 4) :
    |flatMean X m r A v| ≤ 1 + H := by
  have := X.prob
  have h₁ : |∫ ω, (X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0) ∂X.law| ≤
      m * A + (∫ ω, (X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0) ^ 4 ∂X.law) /
        (m * A) ^ 3 := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono (centred_int X _ _).abs
      ((integrable_const (m * A)).add (hi.div_const ((m * A) ^ 3)))
      fun ω => abs_fourth hM).trans (le_of_eq ?_))
    have h := integral_add (μ := X.law) (integrable_const (m * A)) (hi.div_const ((m * A) ^ 3))
    refine h.trans ?_
    rw [integral_const, probReal_univ, one_smul, integral_div]
  rw [flatMean, abs_div, abs_of_pos hM, div_le_iff₀ hM]
  refine h₁.trans ?_
  have h₂ : (∫ ω, (X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0) ^ 4 ∂X.law) / (m * A) ^ 3 ≤
      H * (m * A) := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hH
      _ = _ := by ring
  linarith

/-- The score is convex in the tilt, so its mean changes by at most 2 B η over a distance η ≤ 1. -/
lemma flatMean_move {m r A u σ η B : ℝ} (hM : 0 < m * A) (ht : 0 ≤ m * r) (hσ : |σ| = η)
    (hη₁ : η ≤ 1) (hB : ∀ s : ℝ, |s| ≤ 1 → |flatMean X m r A (u + s)| ≤ B) :
    flatMean X m r A (u + σ) ≤ flatMean X m r A u + 2 * B * η := by
  have := X.prob
  have hη : 0 ≤ η := hσ ▸ abs_nonneg σ
  obtain ⟨τ, hτ, hστ⟩ : ∃ τ : ℝ, |τ| = 1 ∧ σ = η * τ := by
    rcases abs_choice σ with h | h
    · exact ⟨1, abs_one, by rw [← hσ, h, mul_one]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [← hσ, h]; ring⟩
  let Z : ℝ → S → ℝ := fun v ω => X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0
  have hp : ∀ᵐ ω ∂X.law, Z (u + σ) ω ≤ (1 - η) * Z u ω + η * Z (u + τ) ω := by
    filter_upwards [TiltedVariance.ready X] with ω hω
    obtain ⟨cs, x, q, hq, e⟩ := value_best hω.1 hω.2 le_rfl ht ((u + σ) / A) 0
    have h₁ := mul_le_mul_of_nonneg_left (value_le hω.1 hω.2 le_rfl ht (u / A) hq)
      (by linarith : 0 ≤ 1 - η)
    have h₂ := mul_le_mul_of_nonneg_left (value_le hω.1 hω.2 le_rfl ht ((u + τ) / A) hq) hη
    have h₃ : value X ((u + σ) / A) (m * r) x 0 q =
        (1 - η) * value X (u / A) (m * r) x 0 q + η * value X ((u + τ) / A) (m * r) x 0 q := by
      unfold value; rw [hστ]; ring
    simp only [Z]
    rw [e, h₃]
    linarith
  have hZ : ∀ v, Integrable (Z v) X.law := fun v => centred_int X _ _
  have h₁ : ∫ ω, Z (u + σ) ω ∂X.law ≤
      (1 - η) * ∫ ω, Z u ω ∂X.law + η * ∫ ω, Z (u + τ) ω ∂X.law := by
    refine (integral_mono_ae (hZ _) (((hZ u).const_mul _).add ((hZ _).const_mul _)) hp).trans
      (le_of_eq ?_)
    refine (integral_add ((hZ u).const_mul _) ((hZ _).const_mul _)).trans ?_
    rw [integral_const_mul, integral_const_mul]
  have h₂ : flatMean X m r A (u + σ) ≤
      (1 - η) * flatMean X m r A u + η * flatMean X m r A (u + τ) := by
    unfold flatMean
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ hM.le
  have h₃ := (abs_le.1 (hB τ hτ.le)).2
  have h₄ := (abs_le.1 (by simpa using hB 0 (by simp) : |flatMean X m r A u| ≤ B)).1
  nlinarith

/-- Chebyshev at the scale m A, for the score from any age and site. -/
lemma flat_dev {m r A v C s : ℝ} (hM : 0 < m * A) (hs : 0 < s)
    (hZ : MemLp (X.score 0 (m * r) (v / A) 0) 2 X.law)
    (hV : variance (X.score 0 (m * r) (v / A) 0) X.law ≤ C * (m * A) ^ 2) (e : ℝ) (y : ℤ) :
    X.law.real {ω | m * A * (flatMean X m r A v + s) <
      X.score e (m * r) (v / A) y ω - m * r * X.speed 0} ≤ C / s ^ 2 := by
  have := X.prob
  let L : Set ℝ := {a | m * A * (flatMean X m r A v + s) < a - m * r * X.speed 0}
  have hL : MeasurableSet L := measurableSet_lt measurable_const (measurable_id.sub_const _)
  have h₀ := (X.score_law Speed.lineInput e (m * r) (v / A) y).measure_mem_eq hL
  have h₁ : X.law.real {ω | X.score e (m * r) (v / A) y ω ∈ L} =
      X.law.real {ω | X.score 0 (m * r) (v / A) 0 ω ∈ L} := congrArg ENNReal.toReal h₀
  have hmean : m * A * flatMean X m r A v = (∫ ω, X.score 0 (m * r) (v / A) 0 ω ∂X.law) -
      m * r * X.speed 0 := by
    rw [flatMean, mul_div_cancel₀ _ hM.ne', centred_mean]
    rfl
  refine (le_of_eq h₁).trans ?_
  have h₂ := meas_ge_le_variance_div_sq hZ (mul_pos hM hs)
  have h₃ : X.law.real {ω | X.score 0 (m * r) (v / A) 0 ω ∈ L} ≤
      variance (X.score 0 (m * r) (v / A) 0) X.law / (m * A * s) ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
      ((measure_mono fun ω hω => ?_).trans h₂)
    have hω' : m * A * (flatMean X m r A v + s) <
      X.score 0 (m * r) (v / A) 0 ω - m * r * X.speed 0 := hω
    rw [mul_add, hmean] at hω'
    have h₄ : m * A * s ≤ X.score 0 (m * r) (v / A) 0 ω -
        ∫ ω, X.score 0 (m * r) (v / A) 0 ω ∂X.law := by linarith
    exact h₄.trans (le_abs_self _)
  refine h₃.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ C * (m * A) ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hV (sq_nonneg s)
    _ = _ := by ring

/-- The mean is at most the gain of the speed. -/
lemma flatMean_le {m r A v : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (hA : 0 < A) :
    flatMean X m r A v ≤ r * (X.speed (v / A) - X.speed 0) / A := by
  have h := (Ages.ScoreSupply.speed X (v / A)).1 (m * r) (by positivity)
  rw [flatMean, centred_mean, div_le_div_iff₀ (by positivity) hA]
  nlinarith

/-- The gain of the speed is the limit of the mean over N blocks. -/
lemma speed_le {t w L : ℝ} (ht : 0 < t)
    (h : ∀ N : ℕ, 1 ≤ N → X.mean (N * t) w - N * t * X.speed 0 ≤ N * L) :
    t * (X.speed w - X.speed 0) ≤ L := by
  have h₁ : Tendsto (fun N : ℕ => (N:ℝ) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have h₂ := (Ages.ScoreSupply.speed X w).2.comp h₁
  have h₃ : X.speed w ≤ X.speed 0 + L / t := by
    refine le_of_tendsto h₂ ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    change X.mean (N * t) w / (N * t) ≤ _
    rw [div_le_iff₀ (by positivity)]
    have h₄ : (X.speed 0 + L / t) * (N * t) = N * t * X.speed 0 + N * L := by field_simp
    rw [h₄]
    linarith [h N hN]
  have h₄ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 h₃) ht.le
  rwa [mul_div_cancel₀ _ ht.ne'] at h₄

end TetrominoDeposition.Mix.TiltedMean
