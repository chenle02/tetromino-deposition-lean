/-
Le Chen. L:full-gain. Book, Chapter 7. The exceptional families have deterministic peak and
bounded variance.
-/
module

public import TetrominoDeposition.FiniteRing.FullGain.Limit
public import TetrominoDeposition.Ring.CountLimit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

lemma Gain.speed {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {p : Shape}
    (ha : Admissible L μ) (hp : ExceptionalShape L p) (hs : OnlyShape μ p) :
    launchSpeed L μ = pieceHeight (p,false) := by
  have hz := stream_iid L μ
  apply tendsto_nhds_unique (peak_limit ha hz)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : (fun z => peak (height z n) / (n : ℝ)) =ᵐ[streamLaw L μ]
      fun _ => (pieceHeight (p,false) : ℝ) := by
    filter_upwards [Gain.shapes hs hz] with z h
    rw [(Gain.timeline (z := z) ha.1 hp (Gain.fit ha hs) h n).1, mul_div_cancel_left₀ _
      (show (n:ℝ) ≠ 0 by positivity)]
  exact ((integral_congr_ae e).trans (by rw [integral_const, probReal_univ, one_smul])).symm

theorem fullGain.{u} : FullGain.{u} := by
  intro L _ hL
  refine ⟨fun g hw => ⟨Gain.two hw, Gain.census L hL g hw⟩, ?_⟩
  intro μ _ ha p hp hs h w
  refine ⟨Gain.speed ha hp hs, ?_, fun _ _ _ _ _ hz => Gain.variance_limit ha hp hs hz⟩
  intro Ω _ P _ Z hz
  exact (Gain.variance_limit ha hp hs hz).div_atTop tendsto_natCast_atTop_atTop

end TetrominoDeposition.FiniteRing
