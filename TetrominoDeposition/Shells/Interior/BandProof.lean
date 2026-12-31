/-
Le Chen. The two continuum comparisons from the marked grid and disjoint certificates.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CompareCrossings
public import TetrominoDeposition.Shells.Interior.CompareSpacing
public import TetrominoDeposition.Shells.Interior.GridExact
public import TetrominoDeposition.Shells.Interior.GridLaw
public import TetrominoDeposition.Shells.Interior.CertManyFine
public import TetrominoDeposition.Shells.Interior.CertPairFine

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

universe u

/-- Transfer the finite comparison to the two continuum events of S4. -/
theorem bandTransfers : BandTransfers.{u} := by
  intro hc hline α hα Ω _ P _ N B hcl Q μ v
  let g := Cell.stored N B
  let f := Prod.map g g
  have hm := Cell.stored_meas hcl
  have h : GridData (P.prod P) f μ := {
    pres := ⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩
    reg := (hline.2.2 α hα Ω P N B hcl).mono fun _ hw => hw.1
    meas := grid_meas
    law := fun hab n J => grid_law hcl hab n J
    exactness := fun hab => grid_exact hcl hab }
  exact ⟨h.crossings hc v (fun hab hx hm => many_cert_fine hab hx hm),
    h.spacing hc v (fun hab hx hp => pair_cert_fine hab hx hp)⟩

end TetrominoDeposition.Shells.Interior
