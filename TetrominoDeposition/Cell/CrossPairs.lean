/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.SwapTarget
public import TetrominoDeposition.Ordered.Rearrange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def crossPairs (z : (S × T) × (S × T)) := ((z.2.1,z.1.2),(z.1.1,z.2.2))

/-- In two independent pairs with independent components, transpose
only the two first components. -/
lemma cross_law :
    MeasurePreserving crossPairs ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have hh := Ordered.pair_law μ ν
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hm : Measurable (crossPairs (S := S) (T := T)) := by unfold crossPairs; fun_prop
  have h := hh.comp (hs.prod (MeasurePreserving.id (ν.prod ν)))
  refine ⟨hm,?_⟩
  rw [← hh.map_eq, Measure.map_map hm hh.measurable, hh.map_eq]
  exact h.map_eq

lemma pair_rows :
    MeasurePreserving (Ordered.rearrange (O := S) (X := S))
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) :=
  Ordered.pair_law μ μ

end TetrominoDeposition.Cell
