/-
Le Chen. T:sh-order. The fixed-band estimate at a cut. Book, Chapter 20. As in
AnchorMeeting.Interval, with the proposal rate set using only the duration above the cut.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Interval

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell

lemma meeting_band {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) {r t : Time} (hr : r < t)
    {j : ℕ} (hj : 1 ≤ j) {a b η : ℝ} (hb : 0 ≤ b)
    (hη : P.real {ω | anchorScore N t 0 0 ω ∉ Icc a (a+b)} ≤ η) :
    P.real {ω | anchorAncestor 0 r t (N ω) 0 ≠ anchorAncestor 0 r t (N ω) j} ≤
      meetingConstant 1 * (η + (j:ℝ)*(1+b)^2/((t:ℝ)-r)) := by
  have ha : (0:unitInterval) < 1 := zero_lt_one
  have hη' : 0 ≤ η := measureReal_nonneg.trans hη
  let k := (t:ℝ) - r
  have hk : 0 < k := sub_pos.mpr (NNReal.coe_lt_coe.mpr hr)
  have hc := mul_pos (rate_pos ha) hk
  rcases lt_or_ge (matchRate 1 * k) (16*(1+b)) with hs|hs
  · exact measureReal_le_one.trans (small_rate_cost ha hk hj hb hη' hs)
  let δ : unitInterval := ⟨16*(1+b)/(matchRate 1*k),
    div_nonneg (by positivity) hc.le,(div_le_one hc).mpr hs⟩
  have he : (δ:ℝ) * matchRate 1 * k = 16*(1+b) := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ hc.ne'
  have hδ : 32*(1+b) ≤ (δ:ℝ) * k := by
    norm_num [matchRate] at he ⊢
    linarith
  have hm : P.real {ω | Meeting.height 0 (N ω) t 0 ∉ Icc a (a+b)} ≤ η := by
    refine (real_event_le ?_).trans hη
    filter_upwards [Meeting.at_zero h t 0] with ω hw
    rw [hw]
    exact id
  have hp := Meeting.marked h
  have hs' := Meeting.Box.meeting_estimate hp (Competition.fixed_order hp) hr.le hb hδ hm j
  exact large_rate_cost ha hk hj hb hη' hs'

end TetrominoDeposition.Sh.Lower
