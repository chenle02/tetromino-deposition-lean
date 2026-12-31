/-
Le Chen. A mean deficit and a centred fluctuation control the positive shortfall. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BigBudget
public import TetrominoDeposition.Ages.Scales
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β ε Q : ℝ}

lemma small_loss (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hr : r ∈ Icc 1 T)
    (hi : Integrable (X.shortfall u r) X.law) (hP : 8 ≤ P)
    (hd : r*X.speed u-X.mean r u ≤ X.budget u θ T P r/8) :
    (∫ ω, X.shortfall u r ω ∂X.law) ≤ X.budget u θ T P r/4 := by
  obtain ⟨hi',hm,_⟩ := (hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r
    (zero_le_one.trans hr.1)
  have he : (∫ ω, X.shortfall u r ω ∂X.law) ≤ ∫ ω,
      (r*X.speed u-X.mean r u) + |X.score 0 r u 0 ω - X.mean r u| ∂X.law := by
    refine integral_mono hi ((integrable_const _).add (hi'.sub (integrable_const _)).abs) ?_
    intro ω
    change max _ 0 ≤ (r*X.speed u-X.mean r u) + |X.score 0 r u 0 ω - X.mean r u|
    refine max_le ?_ (add_nonneg (sub_nonneg.mpr hm) (abs_nonneg _))
    linarith only [neg_le_abs (X.score 0 r u 0 ω-X.mean r u)]
  have hj : Integrable (fun ω => |X.score 0 r u 0 ω-X.mean r u|) X.law :=
    (hi'.sub (integrable_const _)).abs
  rw [integral_add (integrable_const _) hj,
    integral_const,probReal_univ,one_smul] at he
  have hf := (budget_threshold (θ := θ) hs hu hr (by norm_num : (0:ℝ) < 8) hP).2
  unfold fluct at hf
  linarith only [hd,hf,he]

end Diagram

end TetrominoDeposition.Ages
