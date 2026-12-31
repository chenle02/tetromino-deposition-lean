/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Ratios of the slopes and spatial reaches,
Chapter 20. Compare Ages/RatioWidthOrder. Both orders of the height per unit time occur.
Adapted from Sh/Scales/Ratios.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ} {T t : Time}

lemma slope_ratio (hv : ConvexOn ℝ univ g) (hl : ∀ u v, |g u - g v| ≤ |u-v|)
    (hc : 0 < cap) (he : Upright.Scale.Envelope g L B h cap) (ht : 1 ≤ t) (hT : 1 ≤ T) :
    let d := (B T / T) / (B t / t)
    min 1 d ≤ h T / h t ∧ h T / h t ≤ max 1 d := by
  intro d
  have ht' : 0 < (t : ℝ) := zero_lt_one.trans_le (by exact_mod_cast ht)
  have hT' : 0 < (T : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hT)
  have hb := zero_lt_one.trans_le (he t ht).1
  have hB := zero_lt_one.trans_le (he T hT).1
  have hs := (he t ht).2.1
  have eq (s : Time) (hh : 1 ≤ s) : cutoff g cap s (B s) = h s :=
    (greatest hl hc s (zero_lt_one.trans_le (he s hh).1)).unique (he s hh).2.2.2
  rcases le_total (B T / T) (B t / t) with hle | hle
  · have hd : d ≤ 1 := (div_le_one (div_pos hb ht')).mpr hle
    have hq := cutoff_order hv hl hc hT' ht' hB hb hle
    rw [eq T hT, eq t ht] at hq
    rw [min_eq_right hd, max_eq_left hd]
    exact ⟨(le_div_iff₀ hs).mpr hq.2, (div_le_one hs).mpr hq.1⟩
  · have hd : 1 ≤ d := (one_le_div (div_pos hb ht')).mpr hle
    have hq := cutoff_order hv hl hc ht' hT' hb hB hle
    rw [eq T hT, eq t ht, ← inv_div, inv_mul_le_iff₀ (div_pos (div_pos hB hT') (div_pos hb ht'))] at hq
    rw [min_eq_left hd, max_eq_right hd]
    exact ⟨(one_le_div hs).mpr hq.1, (div_le_iff₀ hs).mpr hq.2⟩

lemma width_between {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x)
    (hlo : min 1 (a / r) ≤ x) (hhi : x ≤ max 1 (a / r)) :
    min a r ≤ a / x ∧ a / x ≤ max a r := by
  constructor
  · rw [le_div_iff₀ hx]
    rcases le_max_iff.mp hhi with hu|hu
    · exact (mul_le_of_le_one_right (le_min ha.le hr.le) hu).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_right a r) hx.le).trans ((le_div_iff₀' hr).mp hu)
  · rw [div_le_iff₀ hx]
    rcases min_le_iff.mp hlo with hu|hu
    · exact (le_max_left a r).trans (le_mul_of_one_le_right (ha.le.trans (le_max_left _ _)) hu)
    exact ((div_le_iff₀' hr).mp hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)

lemma ratios_of_height {C ζ : ℝ} (hv : ConvexOn ℝ univ g)
    (hl : ∀ u v, |g u - g v| ≤ |u-v|) (hc : 0 < cap) (he : Upright.Scale.Envelope g L B h cap)
    (hC : 1 ≤ C) (hζ : 0 < ζ)
    (hu : ∀ t T : Time, 1 ≤ t → t ≤ T → B T / B t ≤ C * ((T : ℝ) / t) ^ (1 - ζ)) :
    Upright.Scale.Ratios B h C 1 ζ := by
  intro t T ht htT r d
  have hT := ht.trans htT
  have ht' : 0 < (t : ℝ) := zero_lt_one.trans_le (by exact_mod_cast ht)
  have hr : 1 ≤ r := (one_le_div ht').mpr (by exact_mod_cast htT)
  have hb := zero_lt_one.trans_le (he t ht).1
  have hB := zero_lt_one.trans_le (he T hT).1
  have hs := slope_ratio hv hl hc he ht hT
  refine ⟨lower_ratio he ht htT, hu t T ht htT, ?_⟩
  refine ⟨?_, ?_, hs⟩
  all_goals
    rw [div_div_div_comm (B T) (T : ℝ) (B t) (t : ℝ)] at hs
    have hw := width_between (div_pos hB hb) (zero_lt_one.trans_le hr)
      (div_pos (he T hT).2.1 (he t ht).2.1) hs.1 hs.2
    unfold Upright.Scale.reach
    rw [div_div_div_comm]
  · rw [one_mul]
    exact (le_min (lower_ratio he ht htT)
      ((Real.rpow_le_rpow_of_exponent_le hr (show (1/8 : ℝ) ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one r))).trans hw.1
  · refine hw.2.trans (max_le ((hu t T ht htT).trans ?_)
      (le_mul_of_one_le_left (zero_le_one.trans hr) hC))
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hr (sub_le_self 1 hζ.le)).trans_eq (Real.rpow_one r))
      (zero_le_one.trans hC)

end TetrominoDeposition.Sh.UprightScales
