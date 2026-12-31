/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Transfer of the allowance at the horizon,
Chapter 20. Compare Ages/WidthOrder. Adapted from Sh/Scales/TerminalScale.lean for the upright
bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Budget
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

variable {K : ℝ}

/-- At the final age the auxiliary slope and width are both between their
original values and K times their original values, including at the cap. -/
lemma terminal_scale (hv : ConvexOn ℝ univ g) (hl : ∀ u v, |g u - g v| ≤ |u-v|)
    (hc : 0 < cap) (he : Upright.Scale.Envelope g L B h cap) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    let D := budget B T K T
    let l := localSlope g cap T D
    h T ≤ l ∧ l ≤ K * h T ∧ Upright.Scale.reach B h T ≤ D / l ∧
      D / l ≤ K * Upright.Scale.reach B h T := by
  rw [budget_end B K hT]
  intro D l
  have ht : 0 < (T : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hT)
  have hb := zero_lt_one.trans_le (he T hT).1
  have hk := zero_lt_one.trans_le hK
  have hd : 0 < D := mul_pos hk hb
  have hbd : B T ≤ D := le_mul_of_one_le_left hb.le hK
  have eq := (greatest hl hc T hb).unique (he T hT).2.2.2
  obtain ⟨h₁,h₂⟩ := cutoff_order hv hl hc ht ht hb hd (div_le_div_of_nonneg_right hbd ht.le)
  rw [eq] at h₁
  rw [eq, div_div_div_cancel_right₀ ht.ne', div_mul_eq_mul_div, div_le_iff₀ hd] at h₂
  have hs := (he T hT).2.1
  have h₃ : B T * l ≤ D * h T := h₂.trans_eq (mul_comm _ _)
  have h₄ : l ≤ K * h T := by
    rw [← mul_le_mul_iff_right₀ hb]
    exact h₃.trans_eq (by unfold D; ring)
  refine ⟨h₁, h₄, (div_le_div_iff₀ hs (hs.trans_le h₁)).mpr h₃, ?_⟩
  rw [Upright.Scale.reach, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left hd.le hs h₁

lemma short_width (hl : ∀ u v, |g u - g v| ≤ |u-v|) (hc : 0 < cap)
    {r : Time} {D : ℝ} (hr : 0 < (r : ℝ)) (hd : 0 < D) :
    D / localSlope g cap r D ≤ max (D / cap) (r : ℝ) := by
  have h₀ := cutoff_lower hl hc hr hd
  rcases min_le_iff.mp h₀ with h₁|h₁
  · exact (div_le_div_of_nonneg_left hd.le hc h₁).trans (le_max_left _ _)
  have hh := div_le_div_of_nonneg_left hd.le (div_pos hd hr) h₁
  rw [div_div_cancel₀ hd.ne'] at hh
  exact hh.trans (le_max_right _ _)

lemma saturated (hl : ∀ u v, |g u - g v| ≤ |u-v|) (hc : cap ∈ Ioc (0 : ℝ) 1)
    {r : Time} {D : ℝ} (hr : 0 < (r : ℝ)) (hd : (r : ℝ) ≤ D) :
    localSlope g cap r D = cap := by
  have he := hr.trans_le hd
  have hm := hc.2.trans ((one_le_div hr).mpr hd)
  exact le_antisymm (greatest hl hc.1 r he).1.1.2
    ((min_eq_left hm).symm.trans_le (cutoff_lower hl hc.1 hr he))

end TetrominoDeposition.Sh.UprightScales
