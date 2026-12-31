/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.TiltBond

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

lemma bond_cost (h : Inputs (cellLaw α) P N M) (hα : 0 < (α:ℝ)) (t : Time)
    (z : ℤ) (u : ℝ) :
    (∫ ω, |bond (sampleScores N M ω) (initialWindow t) u z| ∂P) ≤ bondCost α + |u| := by
  let D := fun v ω => bond (sampleScores N M ω) (initialWindow t) v z
  have hi (v) : Integrable (D v) P := bond_int h _ _ _
  have hj : Integrable (fun ω => |D u ω - D 0 ω|) P := ((hi u).sub (hi 0)).abs
  have ho : (∫ ω, |D 0 ω| ∂P) ≤ bondCost α :=
    (old_mean h t z).trans_le (sigma_bound h hα t)
  calc
    _ ≤ ∫ ω, |D 0 ω| + |D u ω - D 0 ω| ∂P := by
      refine integral_mono (hi u).abs ((hi 0).abs.add hj) fun ω => ?_
      simpa only [add_sub_cancel,add_sub_cancel_left] using abs_add_le (D 0 ω) (D u ω - D 0 ω)
    _ ≤ _ := by
      rw [integral_add (hi 0).abs hj]
      exact add_le_add ho (tilt_cost h t z u).le

/-- Common recent clocks, the mean absolute bond and its response to tilt. -/
theorem cellBonds.{a} : CellBonds.{a} := by
  intro α hα S _ P _ N B h
  have hi := cell_inputs h
  exact ⟨fun s t z => ⟨age_comparison hi s t z,sigma_diff hi s t⟩,
    fun t z u => ⟨bond_int hi _ _ _,bond_mean hi _ _ _,tilt_cost hi t z u,
      bond_cost hi hα t z u⟩⟩

end TetrominoDeposition.Cell
