/-
Le Chen. Choosing the width ratio after the probability exponent. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PanelStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

structure Charge (rate c K C D : ℝ) : Prop where
  scale : 1 ≤ C
  wide : 2 ≤ D
  rate_bound : 4*c*K ≤ rate*C
  loss : 10*rate*C ≤ c*(D/2-1)

lemma choose_charge {rate c K : ℝ} (hl : 0 < rate) (hc : 0 < c) (hK : 0 < K) :
    ∃ C D, Charge rate c K C D := by
  let C := 1 + 4*c*K/rate
  have hs : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have ht : 0 < C := zero_lt_one.trans_le hs
  refine ⟨C,2*(1+10*rate*C/c),hs,?_,?_,?_⟩
  · linarith only [show 0 ≤ 10*rate*C/c by positivity]
  · unfold C
    rw [mul_add,mul_div_cancel₀ _ hl.ne']
    exact le_add_of_nonneg_left (by positivity)
  · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),add_sub_cancel_left,
      mul_div_cancel₀ _ hc.ne']

lemma charge_bounds {rate c K C D B W k d a z : ℝ} (hl : 0 < rate) (hc : 0 < c)
    (h : Charge rate c K C D) (hb : 0 < B) (hw : 0 < W) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hz : z ≤ 2*W*(d+k)) (ha : rate*(a/B) + c/2*d ≤ 4*c*(K*k)) :
    a ≤ C*k*B ∧ (D*k*W ≤ z → a ≤ -4*(C*k*B)) := by
  have hr := mul_le_mul_of_nonneg_right h.rate_bound hk
  constructor
  · apply (div_le_iff₀ hb).mp
    apply le_of_mul_le_mul_left _ hl
    linarith only [hr,ha,mul_nonneg hc.le hd]
  intro he
  have ht : (D/2-1)*k ≤ d := le_of_mul_le_mul_left (by linarith only [he,hz]) hw
  rw [← mul_assoc (-4)]
  apply (div_le_iff₀ hb).mp
  apply le_of_mul_le_mul_left _ hl
  linarith only [ha,hr,mul_le_mul_of_nonneg_right h.loss hk,
    mul_le_mul_of_nonneg_left ht hc.le]

end TetrominoDeposition.Shells.Common
