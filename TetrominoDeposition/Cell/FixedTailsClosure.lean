/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsFirst
public import TetrominoDeposition.Cell.FixedTailsUniform

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

open FixedTails

universe u

/-- The first tails at a tested allowance and the transfer at slope 1/B. -/
theorem fixedTailBridge : FixedTailBridge.{u} := by
  intro α hα ha
  have hf := first hα ha
  refine ⟨hf,?_⟩
  intro v B hv ht
  obtain ⟨t₀,C,c,hC,hc,H⟩ := uniform_bounds hα ha hf ht
  constructor
  · refine ⟨t₀,C,c,hC,hc,?_⟩
    intro Ω _ P _ N M hm
    have he := hv Ω P N M hm
    have hu := H Ω P N M hm
    rw [he] at hu
    refine ⟨he,hu.1,?_⟩
    intro t ht' s hs z hz
    exact (point_tail hm _ _).trans (hu.2 t ht' s hs 0 z hz)
  · refine ⟨t₀,C,c,hC,hc,?_⟩
    intro Ω _ P _ N M hm
    have hu := H Ω P N M hm
    rw [hv Ω P N M hm] at hu
    exact ⟨hu.1,hu.2,local_tails hC hc hu⟩

end TetrominoDeposition.Cell
