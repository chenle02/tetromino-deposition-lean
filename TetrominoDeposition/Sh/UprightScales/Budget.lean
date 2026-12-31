/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Auxiliary height and slope, Chapter 20.
Adapted from Ages/EnvelopeBudget and WidthOrder for the preliminary width. Adapted from
Sh/Scales/Budget.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PartsTarget
public import TetrominoDeposition.Sh.UprightScales.Ratios
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ} {T t : Time}

variable {r p : Time} {K : ℝ}

lemma budget_end (B : Time → ℝ) (K : ℝ) (hT : 1 ≤ T) :
    budget B T K T = K * B T := by
  have hp : 0 < (T : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hT)
  rw [budget, div_self hp.ne', Real.one_rpow, mul_one]

lemma budget_lower (he : Upright.Scale.Envelope g L B h cap) (hK : 0 ≤ K) (hr : r ∈ Icc 1 T) :
    K * B r ≤ budget B T K r := by
  have hr₀ : 0 < (r : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr.1)
  have hT : 0 < (T : ℝ) := hr₀.trans_le (by exact_mod_cast hr.2)
  have h₁ := lower_ratio he hr.1 hr.2
  have h₂ := (le_div_iff₀ (zero_lt_one.trans_le (he r hr.1).1)).mp h₁
  rw [budget, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (by positivity) _))
  rw [mul_comm _ (B r), mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ hr₀.ne', div_self hT.ne', Real.one_rpow, mul_one]

lemma budget_one (he : Upright.Scale.Envelope g L B h cap) (hK : 1 ≤ K) (hr : r ∈ Icc 1 T) :
    1 ≤ budget B T K r :=
  (one_le_mul_of_one_le_of_one_le hK (he r hr.1).1).trans (budget_lower he (zero_le_one.trans hK) hr)

lemma budget_ratio (he : Upright.Scale.Envelope g L B h cap) (hK : 1 ≤ K)
    (hp : 1 ≤ p) (hpr : p ≤ r) (hrT : r ≤ T) :
    budget B T K r / budget B T K p = ((r : ℝ) / p) ^ (1/8 : ℝ) := by
  have hT : 0 < (T : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hp.trans (hpr.trans hrT))
  have hb := zero_lt_one.trans_le (he T (hp.trans (hpr.trans hrT))).1
  unfold budget
  rw [mul_div_mul_left _ _ (mul_pos (zero_lt_one.trans_le hK) hb).ne',
    ← Real.div_rpow (by positivity) (by positivity), div_div_div_cancel_right₀ hT.ne']

lemma local_width_ratio (hv : ConvexOn ℝ univ g) (hl : ∀ u v, |g u - g v| ≤ |u-v|)
    (hc : 0 < cap) (he : Upright.Scale.Envelope g L B h cap) (hK : 1 ≤ K)
    (hp : 1 ≤ p) (hpr : p ≤ r) (hrT : r ≤ T) :
    let D := budget B T K r
    let E := budget B T K p
    let W := (D / localSlope g cap r D) / (E / localSlope g cap p E)
    ((r : ℝ) / p) ^ (1/8 : ℝ) ≤ W ∧ W ≤ (r : ℝ) / p := by
  intro D E W
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hp)
  have hr₀ : 0 < (r : ℝ) := hp₀.trans_le (by exact_mod_cast hpr)
  have hd : 0 < D := zero_lt_one.trans_le (budget_one he hK ⟨hp.trans hpr, hrT⟩)
  have he' : 0 < E := zero_lt_one.trans_le (budget_one he hK ⟨hp, hpr.trans hrT⟩)
  have hde : D / E = ((r : ℝ) / p) ^ (1/8 : ℝ) := budget_ratio he hK hp hpr hrT
  have hle : D / E ≤ (r : ℝ) / p := hde.trans_le
    ((Real.rpow_le_rpow_of_exponent_le ((one_le_div hp₀).mpr (by exact_mod_cast hpr))
      (show (1/8 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have hor : D / r ≤ E / p := by
    rw [div_le_div_iff₀ hr₀ hp₀, mul_comm E]
    exact (div_le_div_iff₀ he' hp₀).mp hle
  obtain ⟨h₁,h₂⟩ := cutoff_order hv hl hc hr₀ hp₀ hd he' hor
  have hx := (lt_min hc (div_pos hd hr₀)).trans_le (cutoff_lower hl hc hr₀ hd)
  have hy := (lt_min hc (div_pos he' hp₀)).trans_le (cutoff_lower hl hc hp₀ he')
  rw [div_div_div_comm] at h₂
  have hw := width_between (div_pos hd he') (div_pos hr₀ hp₀) (div_pos hx hy)
    ((min_le_right _ _).trans ((le_div_iff₀ hy).mpr h₂))
    (((div_le_one hy).mpr h₁).trans (le_max_left _ _))
  rw [min_eq_left hle, max_eq_right hle, ← div_div_div_comm D _ E _] at hw
  rw [← hde]
  exact hw

end TetrominoDeposition.Sh.UprightScales
