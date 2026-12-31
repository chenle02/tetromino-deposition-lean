/-
Le Chen. Admissibility at half of every sufficiently large admissible multiplier. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SmallLoss
public import TetrominoDeposition.Ages.SmallDeficit
public import TetrominoDeposition.Ages.RiseSmall
public import TetrominoDeposition.Ages.HalfAdmit
public import TetrominoDeposition.Ages.LooseBudget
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

lemma large_half {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) :
    ∃ R : ℝ, 2 ≤ R ∧ AtFraction.{v} α fun X => ∀ {u T : ℝ}, |u| ≤ a →
      X.OneHorizon k K u θ cap T → ∀ P, R ≤ P → X.Admissible u θ cap T P →
        X.Admissible u θ cap T (P/2) := by
  obtain ⟨h,c,C,hc',hC,hs⟩ := hi.1
  obtain ⟨M,H,_,_,hv⟩ := hi.2
  obtain ⟨Q,hQ,hq⟩ := loose_budget.{v} ha.1 hc' hC hcap.1 M
  obtain ⟨R,_,hR⟩ := small_deficit hi ha hcap hc hK hθ hQ
  obtain ⟨δ,hδ,hd⟩ := rise_small.{v} hc hK
  let β := min (δ/2) (1/4)
  have hβ : β ∈ Ioc (0:ℝ) (1/4) := ⟨by unfold β; positivity,min_le_right _ _⟩
  obtain ⟨U,hU,hu'⟩ := later_profile hi ha hcap hc hK hθ hQ (half_pos hδ) hβ
  refine ⟨max 8 (max R U),le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro Ω _ X hx u T hu ho P hP had
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  have hv' := (hv Ω X hx).2.1
  obtain ⟨h₁,h₂,h₃⟩ := (show 8 ≤ P ∧ R ≤ P ∧ U ≤ P by simpa only [max_le_iff] using hP)
  refine half_admit h hs' hv' hu hcap.1 (by linarith only [h₁]) had ?_
  intro r hr
  obtain ⟨hD,hl,_,_,hw,hw'⟩ := local_scales (θ := θ) hs' hv' hu hcap.1 had.1 hr
  rcases le_total (Q*r) (X.budget u θ T P r) with hq'|hq'
  · exact hq h hk hs' hv' hu hr.1 hq' hw.le hw'
  obtain ⟨hi',_,hj,_⟩ := admissible_at had hr
  have h₄ := small_loss hs' hu hr hi' h₁ (hR Ω X hx hu ho had hr hq' h₂)
  obtain ⟨hle,hf⟩ := budget_threshold (θ := θ) hs' hu hr (zero_lt_one.trans_le hU) h₃
  obtain ⟨ξ,_,ht⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
  have hm := ((hs'.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r
    (zero_le_one.trans hr.1)).2.1
  have he := hu' Ω X hx hu ho had hr hq' hle r le_rfl hf 0
  have hβ' : δ/2+β ≤ δ := by linarith only [show β ≤ δ/2 from min_le_left _ _]
  have hp := (cone_rise hl (zero_lt_one.trans_le hD) hβ.1 he hm hβ' hδ).trans
    (half_lt_self hδ).le
  have h₅ := hd hk ht (zero_le_one.trans hr.1) hl (zero_lt_one.trans_le hD) hj hp
  exact (add_le_add h₄ h₅).trans (by linarith only [hD])

end Diagram

end TetrominoDeposition.Ages
