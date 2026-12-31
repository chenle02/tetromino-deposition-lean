/-
Le Chen. Halving a duration whose local slope lies below the cap. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.HorizonRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {u θ cap T K r a c C γ M : ℝ}

lemma steer_half (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (hu : |u| ≤ a) (ha : a ≤ 1/4) (hc : cap ∈ Ioo (0:ℝ) a)
    (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hK : 1 ≤ K) (hr : r ∈ Icc 1 T)
    (hl : X.localSlope u θ cap T K r < cap) :
    1 ≤ r/2 ∧ X.localWidth u θ cap T K r / 2 ≤ X.localWidth u θ cap T K (r/2) ∧
      X.budget u θ T K (r/2) = (2:ℝ)^(-θ) * X.budget u θ T K r ∧
      r/2 ≤ (2:ℝ)^(-θ)*r := by
  have hr' := zero_lt_one.trans_le hr.1
  obtain ⟨hD,hh,_,he,_⟩ := local_scales (θ := θ) hs hv hu hc.1 hK hr
  have hκ := (curvature_le hv u hh.le).trans (hl.le.trans (hc.2.le.trans ha))
  have hp : 1 ≤ r/2 := by
    linarith only [hD,he hl,mul_le_mul_of_nonneg_left hκ hr'.le]
  have hpr := (half_lt_self hr').le
  have hw := (localWidth_ratio hs hv hu hc.1 hθ hK hr ⟨hp,hpr⟩).2
  have hb := budget_ratio (θ := θ) hs hu hK hp hpr hr.2
  have hratio : r/(r/2) = 2 := (div_eq_iff (half_pos hr').ne').mpr (by ring)
  rw [hratio] at hw hb
  refine ⟨hp,?_,?_,?_⟩
  · have hpw := (local_scales (θ := θ) hs hv hu hc.1 hK
      (show r/2 ∈ Icc 1 T from ⟨hp,hpr.trans hr.2⟩)).2.2.2.2.1
    exact (div_le_iff₀' zero_lt_two).mpr ((div_le_iff₀ hpw).mp hw)
  · rw [Real.rpow_neg (by norm_num),← hb,inv_div,
      div_mul_cancel₀ _ (budget_pos (θ := θ) hs hu hK hr).ne']
  · have h : (2:ℝ)^(-(1:ℝ)) ≤ (2:ℝ)^(-θ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hθ.2])
    rw [Real.rpow_neg (by norm_num),Real.rpow_one] at h
    rw [div_eq_mul_inv,mul_comm r]
    exact mul_le_mul_of_nonneg_right h hr'.le

end TetrominoDeposition.Ages.Diagram
