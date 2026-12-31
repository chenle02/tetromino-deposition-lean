/-
Le Chen. Restriction of retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRestrictTruncation
public import TetrominoDeposition.Cell.StripRestrictLoss
public import TetrominoDeposition.Cell.StripRestrictSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

open StripRestrict

universe v

/-- Retain the parent-weighted visits on a single event for the division. -/
theorem stripRestrict : StripRestrict.{v} := by
  intro Ω Ξ _ _ P _ Q _ ι J B S R π C hB hb hR hp hc hj A F ha hf ha' hf'
    G w D E Δ V H ht U L
  have hu : NullMeasurableSet U P := ha.diff hf
  have hi : ∀ i ∈ J, Integrable (V i) P := by
    intro i h
    obtain ⟨he,hw,hw',_,hd,_⟩ := ht i h
    exact visit_integrable he hw hw' hd
  have htr : (∑ i ∈ J, 8*B * ∫ ξ, H i ξ ∂Q) ≤ 48*C*R^(-(7988:ℝ))*S^2*π := by
    refine truncation hB hb hR hp hc hj Δ ?_
    intro i h
    obtain ⟨_,_,_,_,_,_,hd,he,_⟩ := ht i h
    exact ⟨hd,he⟩
  have hl : 2*B * (∫ ω in Uᶜ, L ω ∂P) ≤ 96*(C+1)*R^(-(9988:ℝ))*S^2*π := by
    refine loss_sum hR hp hc hj hi ?_
    intro i h
    obtain ⟨he,hw,hw',hx,hd,hd',_⟩ := ht i h
    exact loss hB hb hR hp hc ha hf hf' he hw hw' hx hd hd'
  refine ⟨hu,(measureReal_mono sdiff_subset).trans ha',
    integrable_finsetSum _ hi,htr,hl,restrict_sum hu hi ?_ htr hl⟩
  intro i h
  obtain ⟨_,_,_,_,_,_,_,_,hx⟩ := ht i h
  exact hx

end TetrominoDeposition.Cell
