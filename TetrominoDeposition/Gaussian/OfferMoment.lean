/-
Le Chen. Integrability of the smooth maximum with one additional offer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.SmoothMean
public import TetrominoDeposition.Gaussian.BlockTarget
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

lemma two_logs {τ A B : ℝ} (ht : 0 < τ) (ha : 0 < A) (hb : 0 < B) :
    |τ * Real.log (A+B)| ≤ |τ * Real.log A| + |τ * Real.log B| + τ * Real.log 2 := by
  have h2 : 0 ≤ τ * Real.log 2 :=
    mul_nonneg ht.le (Real.log_nonneg (by norm_num))
  have hlo := mul_le_mul_of_nonneg_left (Real.log_le_log ha (le_add_of_nonneg_right hb.le)) ht.le
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [h2,hlo,neg_le_abs (τ*Real.log A),abs_nonneg (τ*Real.log B)]
  have hhi := mul_le_mul_of_nonneg_left (Real.log_le_log (add_pos ha hb)
    (show A+B ≤ 2 * max A B by linarith only [le_max_left A B,le_max_right A B])) ht.le
  rw [Real.log_mul (by norm_num) (ha.trans_le (le_max_left A B)).ne',mul_add] at hhi
  rcases le_total A B with h|h
  · rw [max_eq_right h] at hhi
    linarith only [hhi,abs_nonneg (τ*Real.log A),le_abs_self (τ*Real.log B)]
  · rw [max_eq_left h] at hhi
    linarith only [hhi,abs_nonneg (τ*Real.log B),le_abs_self (τ*Real.log A)]

lemma block_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {τ : ℝ} {I : Finset ℤ}
    (ht : 0 < τ) (hI : I.Nonempty) (f : ℤ → ℝ) (c : ℝ)
    (X : Ω → Profile ℝ) (z : Ω → ℝ) (hm : Measurable X) (hz : Measurable z)
    (hi : ∀ i, Integrable (fun w => X w i) P) (hj : Integrable z P) :
    Integrable (fun w => blockOffer n τ I f c (X w) (z w)) P := by
  let u := fun i w => X w i / Real.sqrt n + f i
  let b := fun w => z w / Real.sqrt n + c
  have mu (i) : Measurable (u i) :=
    (((measurable_pi_apply i).comp hm).div_const _).add measurable_const
  have mb : Measurable b := (hz.div_const _).add measurable_const
  have mu' := Finset.measurable_fun_sum I
    (f := fun i w => Real.exp (u i w / τ)) (fun i _ => ((mu i).div_const _).exp)
  have ms : Measurable (fun w => blockOffer n τ I f c (X w) (z w)) :=
    measurable_const.mul (mu'.add (mb.div_const _).exp).log
  have hs := smooth_integrable hI ht (z := u) (fun i _ => mu i)
    (fun i _ => ((hi i).div_const _).add (integrable_const _))
  have ib : Integrable b P := (hj.div_const _).add (integrable_const _)
  refine ((hs.abs.add ib.abs).add (integrable_const (τ * Real.log 2))).mono'
    ms.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have h := two_logs ht (sum_exp_pos (τ := τ) hI (fun i => u i w)) (Real.exp_pos (b w / τ))
  rw [Real.log_exp,mul_div_cancel₀ _ ht.ne'] at h
  rw [Real.norm_eq_abs]
  exact h

end TetrominoDeposition.Gaussian
