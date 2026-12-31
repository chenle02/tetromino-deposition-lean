/-
Le Chen. Small intervals and separation of contenders, conditional on line inputs. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Family
public import TetrominoDeposition.Shells.Diameter.Sample
public import TetrominoDeposition.Shells.Diameter.Specialize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

/-- Conditional on the line reader, physical scale, clock law,
ordinary range and cost estimates, one-bin penalty and confined gain. -/
theorem conditionalDiameter : ConditionalDiameter.{u} := by
  intro hline α hα Ω _ P _ N B hcl h f Q μ v S hin p K κ hp hK hκ
  obtain ⟨D,hμ,hS⟩ := sample_data hline hα P N B hcl S hin
  have hfamily := D.family hK
  change D.μ = μ at hμ
  rw [← hμ,← hS]
  exact ⟨D.small hfamily hp hκ,D.pair_cut hfamily,D.pair_layers hfamily⟩

end TetrominoDeposition.Shells.Diameter
