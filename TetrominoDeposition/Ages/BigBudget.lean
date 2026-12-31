/-
Le Chen. A large multiplier makes both the budget and the mean comparison large. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.EnvelopeBudget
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

lemma budget_threshold (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hr : r ∈ Icc 1 T)
    {U : ℝ} (hU : 0 < U) (hP : U ≤ P) :
    U ≤ X.budget u θ T P r ∧ X.fluct r u ≤ X.budget u θ T P r/U := by
  have he := (mul_le_mul_of_nonneg_right hP (add_nonneg zero_le_one
    (X.fluct_nonneg r u))).trans (mul_le_budget (θ := θ) hs hu (hU.le.trans hP) hr)
  exact ⟨(le_mul_of_one_le_right hU.le (le_add_of_nonneg_right
    (X.fluct_nonneg r u))).trans he,(le_div_iff₀' hU).mpr
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hU.le).trans he)⟩

lemma speed_fractions (hQ : 1 ≤ Q) (hb : 0 < b) (z : ℝ) :
    ∃ ε β : ℝ,
      0 < ε ∧ ε ≤ Real.exp (-z) ∧ β ∈ Ioc (0:ℝ) (1/4) ∧ ε+β*Q ≤ b/2 := by
  have hq := zero_lt_one.trans_le hQ
  refine ⟨min (b/4) (Real.exp (-z)),min (1/4) (b/4/Q),by positivity,min_le_right _ _,
    ⟨by positivity,min_le_left _ _⟩,?_⟩
  have hq' := (le_div_iff₀ hq).mp (min_le_right ((1:ℝ)/4) (b/4/Q))
  linarith only [hq',min_le_left (b/4) (Real.exp (-z))]

end Diagram

end TetrominoDeposition.Ages
