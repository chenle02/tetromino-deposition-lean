/-
Le Chen. I6. Adapted from Sh/Lower/MeetingHalf. Book, Chapter 20. Use I1 at the midpoint.
-/
module

public import TetrominoDeposition.Sh.UprightLower.MeetingCut
public import TetrominoDeposition.Sh.UprightLower.MeetingBand
public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell Growth

lemma meeting_half.{u} :
    ∃ a : ℝ, 0 < a ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
      (n:ℝ) ≤ a * (t:ℝ) / (1 + Growth.mad P N t 0)^2 →
      P.real {ω | ¬ Meet N t n ω} ≤ 1/4 := by
  let C := meetingConstant 1
  have hC : 0 < C := meetingConstant_pos (show (0 : unitInterval) < 1 from zero_lt_one)
  let K := 16 * C
  have hK : 0 < K := by unfold K; positivity
  let d := 1 / (8*C*(1+K)^2)
  refine ⟨d/2,by unfold d; positivity,?_⟩
  intro Ω _ P _ N hn t ht n hj hx
  let L := Growth.mad P N t 0
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hT : 0 < (t:ℝ) := NNReal.coe_pos.mpr ((by norm_num : (0:Time) < 2).trans_le ht)
  have htime : (t:ℝ) - ((t/2:Time):ℝ) = (t:ℝ)/2 := by
    push_cast
    ring
  have hk : 0 < (t:ℝ)-((t/2:Time):ℝ) := by rw [htime]; exact half_pos hT
  have hr : t/2 < t := NNReal.coe_lt_coe.mp (sub_pos.mp hk)
  have hx' : (n:ℝ) ≤ d*((t:ℝ)-((t/2:Time):ℝ)) / (1+L)^2 := by
    rw [htime,show d * ((t:ℝ)/2) = d/2 * (t:ℝ) by ring]
    exact hx
  have hm := (barCenteredMiss Ω P N hn t 0).2 K hK
  let b := K * (1 + L)
  let a := Growth.mean P N t 0 - b / 2
  have hp := (meeting_band hn hr hj (a := a) (b := b) (η := 2/K)
    (by unfold b; positivity) hm).trans (Meeting.meeting_error hC hL hk (Nat.cast_nonneg n) hx')
  refine (real_event_le ?_).trans hp
  filter_upwards [(depth_and_good hn).2] with ω hω
  intro hf he
  exact hf (Meet_of_ancestor hω t n he)

end TetrominoDeposition.Sh.Upright.Ties
