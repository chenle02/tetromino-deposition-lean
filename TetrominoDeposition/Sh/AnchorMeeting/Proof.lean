/-
Le Chen. T:sh-order. Common ancestor for the two terminals. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Interval

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting

open Graphical Cell Cell.Retention

/-- Allocate one eighth each to missing the band and to the
separation term. This estimate also applies when the MAD vanishes. -/
lemma meeting_error {C L t j : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (ht : 0 < t)
    (hj : 0 ≤ j) :
    let K := 16 * C
    let c := 1 / (8 * C * (1 + K)^2)
    j ≤ c * t / (1 + L)^2 →
      C * (2 / K + j * (1 + K * (1 + L))^2 / t) ≤ 1/4 := by
  intro K c h
  have hK : 0 < K := by unfold K; positivity
  have hx : (1 + K * (1 + L))^2 ≤ ((1 + K) * (1 + L))^2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hy : j * (1 + L)^2 ≤ c * t := (le_div_iff₀ (by positivity)).mp h
  calc
    _ ≤ C * (2 / K + j * ((1 + K) * (1 + L))^2 / t) := by gcongr
    _ = C * (2 / K + (j * (1 + L)^2) * (1 + K)^2 / t) := by ring
    _ ≤ C * (2 / K + (c * t) * (1 + K)^2 / t) := by gcongr
    _ = 1/4 := by
      unfold c K
      field_simp
      ring

end TetrominoDeposition.Sh.Meeting

namespace TetrominoDeposition.Sh

open Graphical

theorem anchorMeeting.{v} : AnchorMeeting.{v} := by
  obtain ⟨C,hC,hf⟩ := anchorFixedMeeting.{v}
  let K := 16*C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨1 / (8 * C * (1 + K)^2),by positivity,?_⟩
  intro Ω _ P _ N hn t ht u j hj hx
  let L := anchorMad P N t u
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hT : 0 < (t:ℝ) := NNReal.coe_pos.mpr ((by norm_num : (0:Time) < 2).trans_le ht)
  have hm := (anchorCenteredMiss Ω P N hn t u).2 K hK
  let b := K * (1 + L)
  let a := anchorMean P N t u - b / 2
  have hp := (hf Ω P N hn t ht u j hj a b (2/K) (by unfold b; positivity) hm).trans
    (Meeting.meeting_error hC hL hT (Nat.cast_nonneg j) hx)
  let E := {ω | anchorAncestor u 0 t (N ω) 0 = anchorAncestor u 0 t (N ω) j}
  have hq : 1 ≤ P.real E + P.real Eᶜ := by
    simpa only [union_compl_self,probReal_univ] using measureReal_union_le (μ:=P) E Eᶜ
  change P.real Eᶜ ≤ 1/4 at hp
  change 3/4 ≤ P.real E
  linarith

theorem anchorL2.{v} : AnchorL2.{v} :=
  ⟨anchorPathRepeats,anchorRepeatTail,anchorFixedMeeting,anchorCenteredMiss,anchorMeeting⟩

end TetrominoDeposition.Sh
