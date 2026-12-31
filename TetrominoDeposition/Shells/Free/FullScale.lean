/-
Le Chen. The displacement penalty between bin anchors at duration three times the slab.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Full
public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {s : ℝ}

lemma triple_scale (h : S.Physical v) (hs : S.t₀ ≤ s) :
    S.B s ≤ S.B (3*s) ∧ S.B (3*s) ≤ 2*S.B s ∧ S.W (3*s) ≤ 3*S.W s := by
  have hp := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have ht : s ≤ 3*s := by linarith
  have hr := (h.ratios s _ hs ht).2.2
  have hw := Diameter.power_width_linear h hs ht
  rw [mul_div_cancel_right₀ _ hp.ne'] at hr hw
  refine ⟨h.mono hp (hp.trans_le ht) ht,(div_le_iff₀ (h.pos _ hp)).mp (hr.trans ?_),hw⟩
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩

lemma triple_penalty (h : S.Physical v) (hs : S.t₀ ≤ s)
    {z i j : ℤ} {w : History} (hi : w.start = anchor S s z i)
    (hj : w.finish = anchor S s z j) :
    |(i:ℝ)-j|/6 ≤ |(w.displacement:ℝ)| / (2*S.W (3*s)) := by
  have hp := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have hh := Diameter.power_width_pos h (show 0 < 3*s by positivity)
  rw [History.displacement,hj,hi,le_div_iff₀ (by positivity)]
  apply le_trans _ (anchor_distance S s z i j)
  linarith only [mul_le_mul_of_nonneg_left (triple_scale h hs).2.2 (abs_nonneg ((i:ℝ)-j))]

lemma triple_bound {d Z C B T score cost : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ Z)
    (hb : 0 < B) (ht : B ≤ T) (hu : T ≤ 2*B)
    (hp : d/6 - Z ≤ cost/T) (hc : cost ≤ 2*C*B - score) :
    score/B ≤ 2*C + 2*Z - d/6 := by
  rw [div_le_iff₀ hb]
  rw [le_div_iff₀ (hb.trans_le ht)] at hp
  linarith only [hp,hc,mul_le_mul_of_nonneg_left ht hd,mul_le_mul_of_nonneg_left hu hz]

end TetrominoDeposition.Shells.Free
