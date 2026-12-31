/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripSummable

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma strip_infinite (hi : iIndepFun wholeRow μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ) :
    let D := stripDiff μ W X
    (∀ᵐ x ∂μ, Summable (fun i : ℤ => D i x ^ 2)) ∧
    MemLp (stripEnergy D) 2 μ ∧
    (∫ x, stripEnergy D x ^ 2 ∂μ) ≤ 96*B^4 := by
  intro D
  have hm : ∀ i, Measurable (D i) := stripDiff_meas μ W hx
  have he : Measurable (stripEnergy D) := Measurable.tsum fun i => (hm i).pow_const 2
  obtain ⟨hs,hl⟩ := strip_summable_ae hm (supFourth_bound hi hx hb W)
  have hn : 0 ≤ᵐ[μ] (fun x => stripEnergy D x ^ 2) := Eventually.of_forall fun _ => sq_nonneg _
  have hu := (he.pow_const 2).aestronglyMeasurable (μ:=μ)
  refine ⟨hs,(memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr
    ((lintegral_ofReal_ne_top_iff_integrable hu hn).mp (hl.trans_lt ENNReal.ofReal_lt_top).ne),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hu]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Chord

end TetrominoDeposition.Cell
