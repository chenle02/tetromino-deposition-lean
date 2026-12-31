module

public import TetrominoDeposition.Cell.SampleRead
public import TetrominoDeposition.Cell.PairError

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

/-- Only the first event needs approximation. Its finite surrogate
need not be increasing. -/
theorem increasing_pair (h : MarkedClocks α P N B) (ma : MeasurableSet A) (mc : MeasurableSet C)
    (ha : MonotoneByInsertion P α (clocksOf N B) true A)
    (hc : MonotoneByInsertion P α (clocksOf N B) true C) :
    let X := clocksOf N B
    P.real (X ⁻¹' A) * P.real (X ⁻¹' C) ≤ P.real (X ⁻¹' (A ∩ C)) := by
  dsimp only
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨J,V,he⟩ := cylinder_approx (P := P) (clocks_meas h) ma hε
  obtain ⟨S,m,G,f,hf⟩ := read_samples J
  apply (G.pair_error h ma mc ha hc (f ⁻¹' V)).trans
  apply add_le_add_right
  refine le_trans (le_of_eq (measureReal_congr ?_)) he.le
  filter_upwards [field_paths h] with ω hω
  simp only [Set.mem_preimage,Set.mem_symmDiff,mem_cylinder,hf _ hω]

end TetrominoDeposition.Cell
