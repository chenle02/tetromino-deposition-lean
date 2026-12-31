/-
Le Chen. Transferring a small fluctuation from the longer to the shorter duration. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutMedian
public import TetrominoDeposition.Ages.CutMoment
public import TetrominoDeposition.Ages.CutPenalty
public import TetrominoDeposition.Ages.CutCompare
public import TetrominoDeposition.Ages.LaterProfile
import Mathlib.Tactic.FieldSimp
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

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β s d ε Q : ℝ}

def CutTest (X : Diagram Ω) (a θ cap k K Q ρ U : ℝ) : Prop :=
  ∀ {u T P r : ℝ}, |u| ≤ a → X.OneHorizon k K u θ cap T → X.Admissible u θ cap T P →
    r ∈ Icc 1 T → X.budget u θ T P r ≤ Q*r → ∀ t : ℝ, r ≤ t →
    U ≤ X.budget u θ T P r → X.fluct t u ≤ X.budget u θ T P r/U →
    X.fluct r u ≤ ρ * X.budget u θ T P r

lemma cut_test {α : unitInterval} {ρ : ℝ} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hQ : 1 ≤ Q) (hρ : 0 < ρ) :
    ∃ U : ℝ, 1 ≤ U ∧ AtFraction.{v} α fun X => X.CutTest a θ cap k K Q ρ U := by
  obtain ⟨V,hV,hm⟩ := cut_moment.{v} hc hK
  obtain ⟨d,ε,z,β,hd,he,hz,hβ,hde,hb,htail⟩ := cut_parameters hρ hc hK hV
  let δ := min (d/3) (ε/3)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨W,hW,hw⟩ := later_profile hi ha hcap hc hK hθ hQ hδ hβ
  obtain ⟨h,c,C,_,_,hs⟩ := hi.1
  refine ⟨max W (3/(ε*δ)),hW.trans (le_max_left _ _),?_⟩
  intro Ω _ X hx u T P r hu ho had hr hq t ht hU hF
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  have hl := (ho P had.1 r hr).1
  obtain ⟨ξ,_,hξ⟩ := ((ho P had.1 r hr).2.2.2.2.2 had).1
  have hD := budget_pos (θ := θ) hs' hu had.1 hr
  have hp := zero_le_one.trans hr.1
  have hi' := ((hs'.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r hp).1
  obtain ⟨hj,hj'⟩ := hm hk hξ hp hl hD hi'
  refine le_trans (cut_median hi' hD hV hd he hj hj' ?_) (mul_le_mul_of_nonneg_right hde hD.le)
  have h₀ := (cut_penalty hξ hp hl hD (hp.trans ht) hz hβ hk).trans htail
  have h₁ := hw Ω X hx hu ho had hr hq ((le_max_left _ _).trans hU) t ht
    (hF.trans (div_le_div_of_nonneg_left hD.le (zero_lt_one.trans_le hW)
      (le_max_left _ _))) (ξ*r)
  have h₂ := cut_shortfall h hs' hu (hp.trans ht) r (mul_pos hδ hD)
  refine cut_compare h hk hp ht ?_ (h₂.trans ?_) (h₁.trans (min_le_right _ _)) h₀
  · linarith only [mul_le_mul_of_nonneg_right hb hD.le,
      mul_le_mul_of_nonneg_right (show δ ≤ d/3 from min_le_left _ _) hD.le]
  · rw [div_le_iff₀ (mul_pos hδ hD)]
    refine hF.trans ((div_le_div_of_nonneg_left hD.le
      (by positivity : 0 < 3/(ε*δ)) (le_max_right _ _)).trans_eq ?_)
    field_simp

end Diagram

end TetrominoDeposition.Ages
