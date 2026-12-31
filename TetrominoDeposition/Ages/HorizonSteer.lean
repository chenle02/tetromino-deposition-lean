/-
Le Chen. Common constants for the ratios, tails, two starts and steering. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerReach
public import TetrominoDeposition.Ages.SteerRound
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

theorem horizon_steer {α : unitInterval} {a γ k K cap θ : ℝ}
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : AgeInput.{v} α a γ)
    (hc : 0 < k) (hK : 0 < K) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hf : AtFraction.{v} α fun X => X.Choices a cap k K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ L : ℝ, 0 < L ∧ ∀ W : ℝ, L ≤ W →
      AtFraction.{v} α fun X => ∀ u : ℝ, |u| ≤ a → ∀ T : ℝ, X.OneHorizon k W u θ cap T := by
  obtain ⟨⟨h,c,C,_,_,hs⟩,M,H,hM,hH,hi'⟩ := hi
  obtain ⟨P⟩ := steer_plan ha.1 hM hH hc hK hcap.1
  let L := max K (max (1+1/cap) (2*(P.C*steerSeries θ 0)))
  refine ⟨L,hK.trans_le (le_max_left _ _),?_⟩
  intro W hW Ω _ X hX u hu T A hA r hr
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hW
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  obtain ⟨hk,_,hb⟩ := hs Ω X hX
  obtain ⟨hn,hv,_⟩ := hi' Ω X hX
  obtain ⟨hD,hl,hg,ht,hw,hb'⟩ := local_scales (θ := θ) hb hv hu hcap.1 hA hr
  have hd := zero_le_one.trans hD
  have hp := zero_le_one.trans hr.1
  refine ⟨hl,hg,ht,hb'.trans (mul_le_mul_of_nonneg_right h₃ (add_nonneg hp hd)),
    fun p h' => localWidth_ratio hb hv hu hcap.1 hθ hA hr h',fun had => ?_⟩
  obtain ⟨⟨ξ,hz,hξ⟩,ht'⟩ := hf Ω X hX u hu θ hθ T A had r hr
  refine ⟨⟨ξ,hz,hξ.weaken le_rfl hK.le h₁⟩,fun hh =>
    (ht' hh).weaken hw.le le_rfl hK.le h₁,?_⟩
  have hh : 1 ≤ X.localWidth u θ cap T A r :=
    (one_le_div hl).mpr (hg.1.1.2.trans ((show cap ≤ 1 by linarith only [hcap.2,ha.2]).trans hD))
  obtain ⟨t,ht,B,hB,j,hj⟩ := reach_round
    (steer_reach P h hk hn hb hv (hf Ω X hX) ha hM hH hc hcap hu hθ had hr 0) hh
  exact (steering_finish h hk ht.1 hw.le hB.1 ht.2 hB.2 j hj).weaken hp hd h₄

end Diagram

end TetrominoDeposition.Ages
