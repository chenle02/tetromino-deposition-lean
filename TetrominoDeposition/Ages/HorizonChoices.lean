/-
Le Chen. One cap and common path constants at all admissible horizons. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AdmitTail
public import TetrominoDeposition.Ages.ChoiceConstants
public import TetrominoDeposition.Ages.ChoiceScales
public import TetrominoDeposition.Ages.PathProof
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

def Choices (X : Diagram Ω) (a cap k K : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ a → ∀ θ ∈ Ioo (0:ℝ) (1/4), ∀ T P : ℝ,
    X.Admissible u θ cap T P → ∀ r ∈ Icc 1 T,
      let D := X.budget u θ T P r
      let l := X.localSlope u θ cap T P r
      (∃ ξ, (u = 0 → ξ = 0) ∧ X.Tails k K u r l D ξ) ∧
      (l < cap → X.TwoStarts k K u r D (X.localWidth u θ cap T P r))

theorem horizon_choices {α : unitInterval} {a γ : ℝ} (hα : 0 < (α:ℝ))
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : AgeInput.{v} α a γ) :
    ∃ cap ∈ Ioo (0:ℝ) a, ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
      AtFraction.{v} α fun X => X.Choices a cap k K := by
  obtain ⟨η,A,c',C',hη,hA,hc',hC',htest⟩ := conditionalPathTest α hα a ha hi.1
  obtain ⟨⟨h,c,C,hc,hC,hs⟩,V,J,_,_,hv⟩ := hi
  let M := max 2 (4*shortfallConstant a c C V)
  have hM : 2 ≤ M := le_max_left _ _
  obtain ⟨N,L,cap,hN,hMN,he,he',hL,hNL,hAL,hcap,hLc⟩ :=
    choice_scales ha.1 hM hη.1 hA
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc₀ := div_pos hc' (zero_lt_one.trans_le hn)
  have hC₀ := add_pos hC' (Real.exp_pos c')
  obtain ⟨k,K,hk,hK,hk',hK',hpair⟩ := choice_constants.{v} hη.1
    (show 1 ≤ L by linarith only [hL]) hc₀ hC₀
  refine ⟨cap,hcap,k,K,hk,hK,?_⟩
  intro Ω _ X hX u hu θ hθ T P had r hr
  obtain ⟨hkern,_,hb⟩ := hs Ω X hX
  have hspeed := (hv Ω X hX).2.1
  have ht := htest Ω X hX
  have hm := admit_moments hkern hb hspeed hc hC hu hθ had hr hM (le_max_right _ _)
  obtain ⟨hD,hl,hg,htight,_,_⟩ := local_scales (θ := θ) hb hspeed hu hcap.1 had.1 hr
  have hl' : X.localSlope u θ cap T P r ∈ Ioc (0:ℝ) 1 :=
    ⟨hl,hg.1.1.2.trans (by linarith only [hcap.2,ha.2])⟩
  obtain ⟨ξ,hz,hξ⟩ := admissible_tails h hkern hb ht hu hm hr.1 hl' hD hg.1.2 hN
    hMN he hc' hC'
  refine ⟨⟨ξ,hz,hξ.weaken hk' hC₀.le hK'⟩,fun hlt => ?_⟩
  have hw := (one_le_div hl).mpr (hl'.2.trans hD)
  refine hpair X h hkern hξ hl (zero_le_one.trans hr.1) (zero_lt_one.trans_le hD) hw hn ?_
  exact large_gain h hspeed hu ht hm hr.1 hl hD (htight hlt) hn hMN he' hL hNL hAL
    ((mul_le_mul_of_nonneg_left hlt.le (by linarith only [hL])).trans hLc)

end Diagram

end TetrominoDeposition.Ages
