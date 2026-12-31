/-
Le Chen. Proof: the four conditional theorems applied to one
`Diameter.Inputs`. Nothing else.
-/
module

public import TetrominoDeposition.Shells.Physical.Target
public import TetrominoDeposition.Shells.Variables.Closure
public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Shells.Selected.Proof
public import TetrominoDeposition.Shells.Interior.Proof
public import TetrominoDeposition.Cell.CertificateClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Physical

universe u

theorem physicalShells : PhysicalShells.{u} := by
  intro hL α hα Ω _ P _ N B hM g f R μ v X S hS hcost hclock hord hbins hgain hpair hforce
    hcosts hfixed hheights
  have hI : Diameter.Inputs R f S v := ⟨hS, hclock, hord, hbins, hgain⟩
  refine ⟨fun d e p hd he hp => ?_, fun p K κ hp hK hκ => ?_, ?_, ?_⟩
  · exact Variables.conditionalShells hL α hα Ω P N B hM S hS hcost d e p hd he hp
  · exact Diameter.conditionalDiameter hL α hα Ω P N B hM S hI p K κ hp hK hκ
  · exact Selected.conditionalSelected hL α hα Ω P N B hM S hI hfixed hheights
  · exact Interior.conditionalInterior Cell.certificateComparison hL α hα Ω P N B hM S hI hpair
      hforce hcosts

end TetrominoDeposition.Shells.Physical
