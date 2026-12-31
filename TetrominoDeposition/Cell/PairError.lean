module

public import TetrominoDeposition.Cell.JoinBound
public import TetrominoDeposition.Cell.FourSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

open scoped symmDiff

variable (g : Bins ι) {X : Ω → ClockField} {A C : Set ClockField}

lemma Bins.pair_error [Fintype ι] (h : MarkedClocks α P N B)
    (ma : MeasurableSet A) (mc : MeasurableSet C)
    (ha : MonotoneByInsertion P α (clocksOf N B) true A)
    (hc : MonotoneByInsertion P α (clocksOf N B) true C)
    (V : Set (ι → ℕ)) :
    let X := clocksOf N B
    P.real (X ⁻¹' A) * P.real (X ⁻¹' C) ≤
      P.real (X ⁻¹' (A ∩ C)) + P.real (X ⁻¹' ((g.counts ⁻¹' V) ∆ A)) := by
  let X := clocksOf N B
  let E := (g.counts ⁻¹' V) ∆ A
  have mE : MeasurableSet E :=
    (g.meas (Set.to_countable V).measurableSet).symmDiff ma
  have mx := clocks_meas h
  let m := g.massReal P X
  have mn (D) : 0 ≤ m D := fun i => g.nonneg _ i
  have e := four_sum (m A) (m C) (m univ) (m (A ∩ C) + m E) (mn _) (mn _) (mn _)
    (add_nonneg (mn _) (mn _)) (g.sum_mass mx ma) (g.sum_mass mx mc)
    (g.sum_mass mx MeasurableSet.univ)
    ((g.sum_mass mx (ma.inter mc)).add (g.sum_mass mx mE))
    (g.join_bound h ma mc ha hc V)
  simpa only [preimage_univ, probReal_univ, one_mul] using e

end TetrominoDeposition.Cell
