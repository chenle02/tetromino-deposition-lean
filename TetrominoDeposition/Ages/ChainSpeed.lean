/-
Le Chen. Passing a score bound at integer multiples to the speed. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreInput
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C w V p r D : ℝ}

/-- At least half the scores lie below or at the threshold, so the mean
can exceed it by at most four times the fluctuation bound. -/
lemma chain_mean (hb : X.ScoreBounds a c C) (hw : |w| ≤ a+1) (hC : 0 < C) (hp : 0 < p)
    (h : X.law.real {ω | D < X.score 0 p w 0 ω - p*V} ≤ 1/2) :
    X.mean p w - p*V ≤ D + 4*C*Real.sqrt p := by
  obtain ⟨hi,_,hf⟩ := (hb.1 w hw).1 p hp.le
  let E := {ω | 4*C*Real.sqrt p ≤ |X.score 0 p w 0 ω - X.mean p w|}
  have he : X.law.real E ≤ 1/4 := by
    have hi' : Integrable (fun ω => |X.score 0 p w 0 ω - X.mean p w|) X.law :=
      (hi.sub (integrable_const _)).abs
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num) hC) (Real.sqrt_pos.mpr hp) :
      0 < 4*C*Real.sqrt p)
    refine (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) hi' _).trans (hf.trans_eq ?_)
    ring
  by_contra! hbad
  have hall : {ω | D < X.score 0 p w 0 ω - p*V} ∪ E = univ := by
    refine eq_univ_of_forall fun ω => or_iff_not_imp_left.mpr fun hω => ?_
    have ht : X.score 0 p w 0 ω - p*V ≤ D := not_lt.mp hω
    exact le_trans (by linarith only [ht,hbad]) (neg_le_abs (X.score 0 p w 0 ω - X.mean p w))
  have hu := (measureReal_union_le _ _).trans (add_le_add h he)
  rw [hall,measureReal_def,measure_univ,ENNReal.toReal_one] at hu
  norm_num at hu

lemma chain_speed (hb : X.ScoreBounds a c C) (hw : |w| ≤ a+1) (hC : 0 < C) (hr : 0 < r)
    (h : ∀ k : ℕ, 1 ≤ k →
      X.law.real {ω | k*D < X.score 0 (k*r) w 0 ω - k*r*V} ≤ 1/2) :
    r * (X.speed w - V) ≤ D := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)*r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr
  have hm := ((hb.1 w hw).2.2.1.comp ht).sub_const V
  have he : Tendsto (fun k : ℕ => D/r + 4*C * (Real.sqrt (k*r))⁻¹) atTop (𝓝 (D/r)) := by
    have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
    simpa only [Function.comp_apply,mul_zero,add_zero] using ((hi.const_mul (4*C)).const_add (D/r))
  refine (le_div_iff₀' hr).mp (le_of_tendsto_of_tendsto hm he ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hp := mul_pos hk' hr
  calc
    X.mean (k*r) w / (k*r) - V = (X.mean (k*r) w - k*r*V) / (k*r) := by
      rw [sub_div,mul_div_cancel_left₀ _ hp.ne']
    _ ≤ (k*D + 4*C*Real.sqrt (k*r)) / (k*r) :=
      div_le_div_of_nonneg_right (chain_mean hb hw hC hp (h k hk)) hp.le
    _ = D/r + 4*C * (Real.sqrt (k*r))⁻¹ := by
      rw [add_div,mul_div_mul_left _ _ hk'.ne',mul_div_assoc,Real.sqrt_div_self]

end TetrominoDeposition.Ages.Diagram
