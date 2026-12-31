/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma stored_prob (h : MarkedClocks α P N B) : IsProbabilityMeasure (P.map (stored N B)) :=
  (Measure.isProbabilityMeasure_map_iff (stored_meas h).aemeasurable).mpr inferInstance

lemma exchange_law (h : MarkedClocks α P N B) (b : Horizon) :
    let Q := P.map (stored N B)
    let R := Q.prod Q
    MeasurePreserving (exchangeAt b) (R.prod R) (R.prod R) := by
  have := stored_prob h
  have e := pair_rows (P.map (stored N B))
  have s := halfSwap_law h b
  exact e.comp ((s.prod s).comp e)

lemma refill_law (h : MarkedClocks α P N B) (b : Horizon) :
    let Q := P.map (stored N B)
    let R := Q.prod Q
    MeasurePreserving (uncurry (refill b)) (R.prod R) R := by
  have := stored_prob h
  exact measurePreserving_fst.comp (exchange_law h b)

lemma fill_law (h : MarkedClocks α P N B) (b : Horizon) :
    let Q := P.map (stored N B)
    let R := Q.prod Q
    let M := R.prod R
    MeasurePreserving (uncurry (fillAt b)) (M.prod M) M := by
  have := stored_prob h
  let Q := P.map (stored N B)
  have r := refill_law h b
  exact (r.prod r).comp (pair_rows (Q.prod Q))

end TetrominoDeposition.Cell
