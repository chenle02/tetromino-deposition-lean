/-
Le Chen. The three conditional continuum comparisons on the original marked line. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.ReadUses
public import TetrominoDeposition.Shells.Transfers.FreeBound
public import TetrominoDeposition.Shells.Transfers.ScoreLimit
public import TetrominoDeposition.Shells.Interior.BandProof
public import TetrominoDeposition.Cell.IntegerSpeed
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

universe u

lemma uses {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure AxisZ} {f : Ω → AxisZ} {v : ℝ} (h : GridData P f μ)
    (hc : Cell.CertificateComparison) (hs : SpatialLaw μ) (hv : 0 ≤ v) :
    UseTransfer μ v := by
  intro a b hab r x y _ hx
  obtain ⟨B,hb⟩ := success_reads (a := a) (b := b) (r := r) (y := y) hv hx
  refine ⟨B,hb,?_⟩
  intro i j
  obtain ⟨A,ha⟩ := two_uses_reads (a := a) (b := b) (r := r) (y := y+i) (z := y+j) hv hx
  refine ⟨A,ha,score_limit h hv hx hb (μ A) ?_⟩
  intro w hw hwx
  obtain ⟨D,hd⟩ := success_reads (a := a) (b := b) (r := r) (y := y) hv hw
  exact ⟨D,hd,lower_level h hc hs hab hv hx hwx ha hd⟩

/-- S0 conditional transfers, including the free-time comparison
for two bands with arbitrary integer translates of one centre. -/
theorem conditionalTransfers : ConditionalTransfers.{u} := by
  intro hc hline α hα Ω _ P _ N B hcl Q μ v
  refine ⟨bandTransfers hc hline α hα Ω P N B hcl,?_⟩
  let g := Cell.stored N B
  let f := Prod.map g g
  have hm := Cell.stored_meas hcl
  have h : GridData (P.prod P) f μ := {
    pres := ⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩
    reg := (hline.2.2 α hα Ω P N B hcl).mono fun _ hw => hw.1
    meas := grid_meas
    law := fun hab n J => grid_law hcl hab n J
    exactness := fun hab => grid_exact hcl hab }
  have hv : 0 ≤ v := zero_le_one.trans (Cell.speed_bounds (Cell.cell_inputs hcl) .output 0).1
  exact uses h hc (spatial_law hcl) hv

end TetrominoDeposition.Shells.Transfers
