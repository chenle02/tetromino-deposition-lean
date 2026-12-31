/-
Le Chen. Recovering the speed by repeating the mean-centred piece. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SmallScores
public import TetrominoDeposition.Ages.FineTail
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

def SmallDeficit (X : Diagram Ω) (a θ cap k K Q R : ℝ) : Prop :=
  ∀ {u T P r : ℝ}, |u| ≤ a → X.OneHorizon k K u θ cap T → X.Admissible u θ cap T P →
    r ∈ Icc 1 T → X.budget u θ T P r ≤ Q*r → R ≤ P →
      r*X.speed u-X.mean r u ≤ X.budget u θ T P r/8

lemma small_deficit {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hQ : 1 ≤ Q) :
    ∃ R : ℝ, 1 ≤ R ∧ AtFraction.{v} α fun X => X.SmallDeficit a θ cap k K Q R := by
  obtain ⟨A,hA,ht⟩ := fine_tail.{v} hc hK
  obtain ⟨V,hV,hv⟩ := chainCost_decay
  let b := min 1 (1/8/V)
  have hb : 0 < b := by unfold b; positivity
  have hb' : V*b ≤ 1/8 := (le_div_iff₀' hV).mp (min_le_right _ _)
  obtain ⟨R,hR,hr'⟩ := small_scores hi ha hcap hc hK hθ hQ hA hb
  obtain ⟨h,c,C,_,hC,hs⟩ := hi.1
  refine ⟨R,hR,?_⟩
  intro Ω _ X hx u T P r hu ho had hr hq hP
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  have hl := (ho P had.1 r hr).1
  obtain ⟨ξ,_,hξ⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
  have hD := budget_pos (θ := θ) hs' hu had.1 hr
  have hp := zero_lt_one.trans_le hr.1
  have hsmall := ht hk hξ hp hl hD hb (min_le_left _ _) (fine_score_deficit hs' hu hr had)
    (hr' Ω X hx hu ho had hr hq hP)
  have hA' := zero_lt_one.trans_le hA
  have he := full_speed h hk hs' hC hsmall hp (div_pos (mul_pos hl hb) hA')
    (mul_pos hb hD) (hu.trans (le_add_of_nonneg_right zero_le_one)) hv
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_right hb' hD.le]

end Diagram

end TetrominoDeposition.Ages
