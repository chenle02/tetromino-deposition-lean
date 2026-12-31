/-
Le Chen. Displacement bound over any steering interval on the horizon. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LastStretch
public import TetrominoDeposition.Ages.NoiseFloor
public import TetrominoDeposition.Ages.HorizonChoices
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

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β ε Q : ℝ}

def LastIntervals (X : Diagram Ω) (a θ cap k K A B : ℝ) : Prop :=
  ∀ {u T P r : ℝ}, |u| ≤ a → X.OneHorizon k K u θ cap T → X.Admissible u θ cap T P →
    r ∈ Icc 1 T → ∀ p ∈ Icc 0 (K*(r+X.budget u θ T P r)), ∃ b : ℝ,
      X.LastTail u p (X.localSlope u θ cap T P r) b (X.budget u θ T P r) A B

lemma last_intervals {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (θ : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ AtFraction.{v} α fun X => X.LastIntervals a θ cap k K A B := by
  obtain ⟨⟨h,c,C,hc',hC,hb⟩,M,H,_,hH,hv⟩ := hi
  let Q := max (2*K) (max (1/cap) ((48*H+1+4*C*Real.sqrt H)/H))
  have hQ : 2*K ≤ Q := le_max_left _ _
  obtain ⟨A,L,hA,hL,ht⟩ := last_pieces.{v} hc hK (mul_pos zero_lt_two hK)
  obtain ⟨E,hE,he⟩ := search_full_lower.{v} ha hc' hC ((mul_pos zero_lt_two hK).trans_le hQ)
  refine ⟨max A E,max L (Real.exp 6),lt_max_of_lt_left (zero_lt_one.trans_le hA),
    lt_max_of_lt_left hL,?_⟩
  intro Ω _ X hx u T P r hu ho had hr p hp
  obtain ⟨hk,_,hs⟩ := hb Ω X hx
  obtain ⟨hn,hs',_⟩ := hv Ω X hx
  obtain ⟨hD,hl,hg,htight,_,_⟩ := local_scales (θ := θ) hs hs' hu hcap.1 had.1 hr
  have hd := zero_lt_one.trans_le hD
  have hr' := zero_le_one.trans hr.1
  rcases le_total (X.budget u θ T P r) r with hle|hle
  · obtain ⟨ξ,_,hξ⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
    have hp' : p ≤ 2*K*r := by linarith only [hp.2,mul_le_mul_of_nonneg_left hle hK.le]
    exact ⟨_,(ht h hk hξ hr' hl hd hp.1 hp').weaken hd.le (le_max_left _ _) (le_max_left _ _)⟩
  have h₁ : 1/cap ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ := noise_floor hk hs hs' hn ha.1 hH hC u
  have hv' : -Q ≤ X.speed u := (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))).trans h₂
  have hcap' := hcap.2.le.trans (ha.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hp' : p ≤ Q*X.budget u θ T P r := by
    linarith only [hp.2,mul_le_mul_of_nonneg_left hle hK.le,mul_le_mul_of_nonneg_right hQ hd.le]
  have hh : X.localSlope u θ cap T P r = cap := by
    refine hg.1.1.2.antisymm (hg.2 ⟨⟨hcap.1.le,le_rfl⟩,?_⟩)
    exact (mul_le_of_le_one_right hr' ((curvature_le hs' u hcap.1.le).trans hcap')).trans hle
  rw [hh]
  exact ⟨_,((he h hk hs hu hv' hcap.1 hcap' h₁ hD hp.1 hp').last hcap.1 hd hE).weaken
    hd.le (le_max_right _ _) (le_max_right _ _)⟩

end Diagram

end TetrominoDeposition.Ages
