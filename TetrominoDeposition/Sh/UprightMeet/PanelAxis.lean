/-
Le Chen. T:sh-order, I10i V.2. The law on the two clock halves. Book, Chapter 20. See
Shells.ClockLaw.Separate.
-/
module

public import TetrominoDeposition.Sh.UprightMeetingsTarget
public import TetrominoDeposition.Shells.ClockLaw.Separate
public import TetrominoDeposition.Shells.LineInput.Product
public import TetrominoDeposition.Sh.Physical
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical (Counts Clocks)
open Shells

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} (hN : Clocks P N)

include hN

lemma edge_clocks : MarkedClocks 1 P N (fun _ => full) :=
  Cell.all_true (physicalInputs Ω P N hN (1,true) (.inr rfl))

lemma axis_meas : Measurable (Cell.stored N (fun _ => full)) :=
  Cell.stored_meas (edge_clocks hN)

lemma axis_prob : IsProbabilityMeasure (P.map (Cell.stored N (fun _ => full))) :=
  (Measure.isProbabilityMeasure_map_iff (axis_meas hN).aemeasurable).mpr inferInstance

lemma axis_law :
    (P.map (Cell.stored N (fun _ => full))).prod (P.map (Cell.stored N (fun _ => full))) =
      (P.prod P).map (Prod.map (Cell.stored N (fun _ => full)) (Cell.stored N (fun _ => full))) :=
  Measure.map_prod_map P P (axis_meas hN) (axis_meas hN)

lemma axis_support :
    ∀ᵐ w ∂P.prod P,
      RegularAxis (Prod.map (Cell.stored N (fun _ => full)) (Cell.stored N (fun _ => full)) w) ∧
      FiniteSearch (Prod.map (Cell.stored N (fun _ => full)) (Cell.stored N (fun _ => full)) w) :=
  LineInput.stored_pair (edge_clocks hN)

lemma axis_transport {E : Set Cell.AxisZ} (hE : MeasurableSet E) :
    ((P.map (Cell.stored N (fun _ => full))).prod (P.map (Cell.stored N (fun _ => full)))).real E =
      (P.prod P).real {w |
        Prod.map (Cell.stored N (fun _ => full)) (Cell.stored N (fun _ => full)) w ∈ E} := by
  rw [axis_law hN]
  exact congrArg ENNReal.toReal (Measure.map_apply ((axis_meas hN).prodMap (axis_meas hN)) hE)

end TetrominoDeposition.Sh.Upright.Trace.Meet
