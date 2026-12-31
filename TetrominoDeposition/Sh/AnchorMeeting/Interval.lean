/-
Le Chen. T:sh-order. Real intervals and the score at zero. Book, Chapters 13 and 20. The numerical
estimates are those of Cell.MeetingNumbers at unit sticky fraction. Integrability follows directly
from the depth law.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Upper

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting

open Graphical Cell Cell.Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma at_zero (h : Clocks P N) (t : Time) (u : ℝ) :
    (fun ω => height u (N ω) t 0) =ᵐ[P] anchorScore N t u 0 := by
  filter_upwards [(depth_and_good h).2] with ω hn
  simpa only [height,xi,anchorScore,Int.cast_zero,mul_zero,add_zero] using run_score hn t u 0

/-- The three-input search bounds the anchor score by an
integrable multiple of the depth on this same interval. -/
lemma integrable_zero (h : Clocks P N) (t : Time) (u : ℝ) :
    Integrable (anchorScore N t u 0) P := by
  have hm : Measurable fun ω => height u (N ω) t 0 :=
    (Box.line_meas u t 0).comp (history_meas.comp h.1)
  have hd := ((twoSearches.2 Ω P N h).1 .output {0} {-1,0,1} 0 t zero_le 0).2.2.1
  apply (hd.const_mul (1+|u|)).mono' (hm.aestronglyMeasurable.congr (at_zero h t u))
  filter_upwards [search_event h] with ω hw
  have hs := (scoreMaxima 1 one_mem (N ω) hw.1 full 0 (initialWindow t) u).2 hw.2 .output
  rw [Real.norm_of_nonneg (show 0 ≤ anchorScore N t u 0 ω from hs.2.1)]
  exact hs.2.2.1

end TetrominoDeposition.Sh.Meeting

namespace TetrominoDeposition.Sh

open Graphical Cell

theorem anchorFixedMeeting.{v} : AnchorFixedMeeting.{v} := by
  have ha : (0:unitInterval) < 1 := zero_lt_one
  refine ⟨meetingConstant 1, meetingConstant_pos ha, ?_⟩
  intro Ω _ P _ N h t ht u j hj a b η hb hη
  have hη' : 0 ≤ η := measureReal_nonneg.trans hη
  have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr ((by norm_num : (0:Time) < 2).trans_le ht)
  have hc := mul_pos (rate_pos ha) ht'
  rcases lt_or_ge (matchRate 1 * t) (16*(1+b)) with hs|hs
  · exact measureReal_le_one.trans (small_rate_cost ha ht' hj hb hη' hs)
  let δ : unitInterval := ⟨16*(1+b)/(matchRate 1*t),
    div_nonneg (by positivity) hc.le,(div_le_one hc).mpr hs⟩
  have he : (δ:ℝ) * matchRate 1 * t = 16*(1+b) := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ hc.ne'
  have hδ : 32*(1+b) ≤ (δ:ℝ) * ((t:ℝ) - ((0:Time):ℝ)) := by
    norm_num [matchRate] at he ⊢
    linarith
  have hm : P.real {ω | Meeting.height u (N ω) t 0 ∉ Icc a (a+b)} ≤ η := by
    refine (real_event_le ?_).trans hη
    filter_upwards [Meeting.at_zero h t u] with ω hw
    rw [hw]
    exact id
  have hp := Meeting.marked h
  have hs' := Meeting.Box.meeting_estimate hp (Competition.fixed_order hp) zero_le hb hδ hm j
  simp only [NNReal.coe_zero,sub_zero] at hs'
  exact large_rate_cost ha ht' hj hb hη' hs'

theorem anchorCenteredMiss.{v} : AnchorCenteredMiss.{v} := by
  intro Ω _ P _ N h t u
  have hi := Meeting.integrable_zero h t u
  refine ⟨hi,?_⟩
  intro K hK b a
  let X := fun ω => anchorScore N t u 0 ω - anchorMean P N t u
  have hx : Integrable X P := hi.sub (integrable_const _)
  have hm : 0 ≤ anchorMad P N t u := integral_nonneg fun _ => abs_nonneg _
  have hb : 0 < b := mul_pos hK (by linarith)
  have he : (∫ ω, |X ω| ∂P) ≤ b / 2 * (2/K) := by
    change anchorMad P N t u ≤ K * (1 + anchorMad P N t u) / 2 * (2/K)
    field_simp
    linarith
  refine (measureReal_mono ?_).trans (Competition.absolute_tail hx (half_pos hb) he)
  intro ω hw
  change b / 2 < |anchorScore N t u 0 ω - anchorMean P N t u|
  by_contra! hn
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  exact hw (show anchorScore N t u 0 ω ∈ Icc a (a+b) from
    ⟨by unfold a; linarith,by unfold a; linarith⟩)

end TetrominoDeposition.Sh
