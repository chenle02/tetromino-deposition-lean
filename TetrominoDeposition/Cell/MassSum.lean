module

public import TetrominoDeposition.Cell.AtomMass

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

variable (g : Bins ι) [Fintype ι] {X : Ω → ClockField}

lemma Bins.sum_mass (mx : Measurable X) (hm : MeasurableSet D) :
    HasSum (g.massReal P X D) (P.real (X ⁻¹' D)) := by
  let A := fun n => X ⁻¹' g.atom D n
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have hu : ⋃ i, A i = X ⁻¹' D := by
    ext ω
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,
      fun h => mem_iUnion.mpr ⟨g.counts (X ω),h,rfl⟩⟩
  have he : ∑' i, P (A i) = P (X ⁻¹' D) :=
    (measure_iUnion hd (fun i => mx (g.atom_meas hm i))).symm.trans (congrArg P hu)
  have hf : ∑' i, P (A i) ≠ ∞ := by rw [he]; exact measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i)),he] at h
  exact h

end TetrominoDeposition.Cell
