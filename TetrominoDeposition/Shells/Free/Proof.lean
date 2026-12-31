/-
Le Chen. Conditional free-time estimate on the ordinary marked line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Combine
public import TetrominoDeposition.Cell.IntegerSpeed
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

universe u

/-- Exponential moments between bins, uniform in the two free times.
The extension uses two increasing events and duration 3s. -/
theorem conditionalFreeTimes : ConditionalFreeTimes.{u} := by
  intro hline α hα Ω _ P _ N B hcl g f R Q μ v S h hclock hbins hcost
  have hm := Cell.stored_meas hcl
  have hf : MeasurePreserving f R μ :=
    ⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩
  have hg : ∀ᵐ ω ∂R, RegularAxis (f ω) :=
    (hline.2.2 α hα Ω P N B hcl).mono fun _ hw => hw.1
  have hv : 0 ≤ v 0 := zero_le_one.trans (Cell.speed_bounds (Cell.cell_inputs hcl) .output 0).1
  exact estimate hf hg (fun X hx => (hline.2.1 X hx).1) hv h hclock hbins hcost

end TetrominoDeposition.Shells.Free
