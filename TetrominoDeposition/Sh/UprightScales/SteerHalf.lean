/-
Le Chen. I4a, following SQ1 Q4c. Halving the time decreases the width by at most a factor
of two. Adapted from Ages/SteerHalf. Adapted from Sh/Scales/SteerHalf.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales.Control

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

variable {g : ℝ → ℝ} {B h L : Time → ℝ} {ν : Measure (Profile ℝ)}
  {cap K : ℝ} {r T : Time}

def width (g : ℝ → ℝ) (B : Time → ℝ) (cap : ℝ) (T : Time) (K : ℝ) (r : Time) : ℝ :=
  budget B T K r / localSlope g cap r (budget B T K r)

lemma width_pos (hm : Model.{u} g L ν) (he : Regular g L B h cap)
    (hK : 1 ≤ K) (hr : r ∈ Icc 1 T) : 0 < width g B cap T K r :=
  let hd := zero_lt_one.trans_le (budget_one he.2.1 hK hr)
  div_pos hd (local_pos hm he.1.1 hr.1 hd)

lemma steer_half (hm : Model.{u} g L ν) (he : Regular g L B h cap) (hc : cap ≤ 1/4)
    (hK : 1 ≤ K) (hr : r ∈ Icc 1 T) (hl : localSlope g cap r (budget B T K r) < cap) :
    1 ≤ r/2 ∧ width g B cap T K r / 2 ≤ width g B cap T K (r/2) ∧
      budget B T K (r/2) = (2:ℝ)^(-(1/8:ℝ)) * budget B T K r ∧
      (r:ℝ)/2 ≤ (2:ℝ)^(-(1/8:ℝ))*(r:ℝ) := by
  have hr' : 0 < (r:ℝ) := zero_lt_one.trans_le (by exact_mod_cast hr.1)
  have hD := budget_one he.2.1 hK hr
  have hd := zero_lt_one.trans_le hD
  have hs := local_pos hm he.1.1 hr.1 hd
  have ht := cutoff_tight hm.lip he.1.1 hr' hd hl
  change (r:ℝ) * (g (localSlope g cap r (budget B T K r)) - g 0) = budget B T K r at ht
  have hv := (abs_le.mp (hm.lip (localSlope g cap r (budget B T K r)) 0)).2
  rw [sub_zero,abs_of_pos hs] at hv
  have hp : 1 ≤ r/2 := by
    have h₁ : (1:ℝ) ≤ (r:ℝ)/2 := by
      linarith only [hD,ht,mul_le_mul_of_nonneg_left (hv.trans (hl.le.trans hc)) hr'.le]
    exact_mod_cast h₁
  have hpr : r/2 ≤ r := half_le_self (show (0:Time) ≤ r from bot_le)
  have hw := (local_width_ratio hm.convex hm.lip he.1.1 he.2.1 hK hp hpr hr.2).2
  have hb := budget_ratio he.2.1 hK hp hpr hr.2
  have hratio : (r:ℝ)/((r/2 : Time):ℝ) = 2 := by
    rw [NNReal.coe_div,NNReal.coe_ofNat]
    exact (div_eq_iff (half_pos hr').ne').mpr (by ring)
  rw [hratio] at hw hb
  refine ⟨hp,?_,?_,?_⟩
  · have hpw := width_pos hm he hK (show r/2 ∈ Icc 1 T from ⟨hp,hpr.trans hr.2⟩)
    exact (div_le_iff₀' zero_lt_two).mpr ((div_le_iff₀ hpw).mp hw)
  · rw [Real.rpow_neg (by norm_num),← hb,inv_div,div_mul_cancel₀ _ hd.ne']
  · have h : (2:ℝ)^(-(1:ℝ)) ≤ (2:ℝ)^(-(1/8:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg (by norm_num),Real.rpow_one] at h
    rw [div_eq_mul_inv,mul_comm (r:ℝ)]
    exact mul_le_mul_of_nonneg_right h hr'.le

end TetrominoDeposition.Sh.UprightScales.Control
