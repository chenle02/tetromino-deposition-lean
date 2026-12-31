/-
Le Chen. Uniform score tails at a small fraction of the budget. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BigBudget
public import TetrominoDeposition.Ages.FineScore
public import TetrominoDeposition.Ages.ConeBox
public import TetrominoDeposition.Ages.LaterProfile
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

def SmallScores (X : Diagram Ω) (a θ cap k K Q A b R : ℝ) : Prop :=
  ∀ {u T P r : ℝ}, |u| ≤ a → X.OneHorizon k K u θ cap T → X.Admissible u θ cap T P →
    r ∈ Icc 1 T → X.budget u θ T P r ≤ Q*r → R ≤ P →
    ∀ z : ℝ, 1 ≤ z → ∀ F : Finset ℤ,
    (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ A*X.localWidth u θ cap T P r) →
      X.law.real {ω | ∃ y ∈ F, z*(b/2*X.budget u θ T P r) <
        X.score 0 r u y ω - X.mean r u} ≤ Real.exp (-z)

lemma small_scores {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4))
    (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hb : 0 < b) :
    ∃ R : ℝ, 1 ≤ R ∧ AtFraction.{v} α fun X => X.SmallScores a θ cap k K Q A b R := by
  obtain ⟨⟨h,c,C,_,_,hs⟩,M,_,_,_,hv⟩ := And.intro hi.1 hi.2
  obtain ⟨U,Z,_,_,hf⟩ := fine_score.{v} hc hK hθ hcap.1 (half_pos hb) hA a c C γ M
  obtain ⟨ε,β,he,he',hβ,hsize⟩ := speed_fractions hA hb Z
  obtain ⟨W,hW,hl⟩ := later_profile hi ha hcap hc hK hθ hQ he hβ
  refine ⟨max W (Q*U),hW.trans (le_max_left _ _),?_⟩
  intro Ω _ X hx u T P r hu ho had hr hq hP z hz F hF
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  obtain ⟨hW',hU'⟩ := max_le_iff.mp hP
  have hQ' := zero_lt_one.trans_le hQ
  rcases le_total Z z with hZ|hZ
  · have hu' := le_of_mul_le_mul_left
      ((hU'.trans (budget_threshold (θ := θ) hs' hu hr (zero_lt_one.trans_le had.1)
        le_rfl).1).trans hq) hQ'
    exact hf h hk hs' (hv Ω X hx).2.1 hu had.1 hr hu' had ho z hZ F hF
  obtain ⟨hd,hf'⟩ := budget_threshold (θ := θ) hs' hu hr (zero_lt_one.trans_le hW) hW'
  have h₁ := hl Ω X hx hu ho had hr hq hd r le_rfl hf'
  have hz' := hsize.trans (le_mul_of_one_le_left (half_pos hb).le hz)
  rw [← mul_assoc]
  exact (cone_box (ho P had.1 r hr).1 (zero_lt_one.trans_le (hW.trans hd))
    hβ.1 h₁ he.le hz' F hF).trans (he'.trans (Real.exp_le_exp.mpr (neg_le_neg hZ)))

end Diagram

end TetrominoDeposition.Ages
