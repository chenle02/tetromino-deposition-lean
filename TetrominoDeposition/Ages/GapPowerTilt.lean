/-
Le Chen. A small cutoff forces a positive speed increment at the given tilt. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Envelope
public import TetrominoDeposition.Ages.Cutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C γ V cap D ξ : ℝ}

lemma gap_power_even (hv : X.SpeedInput a γ V) (b : ℝ) :
    X.curvature 0 |b| = X.speed b - X.speed 0 := by
  have he := hv.2.2.1
  have hb : X.speed |b| = X.speed b := by
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,he]
  rw [curvature,zero_add,zero_sub,he,hb]
  ring

/-- It suffices to use the lower bound one for the envelope. -/
lemma gap_power_tilt (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ V)
    (ha : 0 < a) (hc : cap ∈ Ioc (0:ℝ) 1) (hξ : 0 < ξ) (hD : 1 ≤ D)
    (hh : ∀ t : ℝ, 1 ≤ t → X.slope 0 (1/8) cap t ≤ D*t^(-ξ))
    (b : ℝ) (hb : |b| ≤ cap) :
    ((2*D)^ξ⁻¹)⁻¹ * |b|^ξ⁻¹ ≤ X.speed b-X.speed 0 := by
  by_cases hb₀ : b = 0
  · rw [hb₀,abs_zero,Real.zero_rpow (inv_pos.mpr hξ).ne',mul_zero,sub_self]
  have hp := abs_pos.mpr hb₀
  have hd := zero_lt_one.trans_le hD
  let t := (2*D/|b|)^ξ⁻¹
  have ht : 1 ≤ t :=
    Real.one_le_rpow ((one_le_div hp).mpr ((hb.trans hc.2).trans
      (by linarith only [hD]))) (inv_pos.mpr hξ).le
  have ht₀ := zero_lt_one.trans_le ht
  have hpow : t^ξ = 2*D/|b| := Real.rpow_inv_rpow (by positivity) hξ.ne'
  have hlt : X.slope 0 (1/8) cap t < |b| := by
    refine (hh t ht).trans_lt ?_
    rw [Real.rpow_neg ht₀.le,hpow,inv_div,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [mul_pos hd hp]
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have hB : 1 ≤ X.envelope 0 (1/8) t :=
    (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/8)).trans (envelope_lower hs hu ht)
  have he : X.envelope 0 (1/8) t < t*X.curvature 0 |b| := by
    refine lt_of_not_ge fun h => hlt.not_ge ?_
    exact (cutoff_greatest hv hc.1 ht₀ (zero_lt_one.trans_le hB) 0).2 ⟨⟨hp.le,hb⟩,h⟩
  rw [← gap_power_even hv b]
  refine le_trans ?_ ((div_le_iff₀' ht₀).mpr (hB.trans he.le))
  unfold t
  rw [one_div,Real.div_rpow (by positivity) hp.le,inv_div,inv_mul_eq_div]

end TetrominoDeposition.Ages.Diagram
