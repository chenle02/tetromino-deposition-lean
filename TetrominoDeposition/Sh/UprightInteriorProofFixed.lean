/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. The four
estimates for one clock law and invariance under a change of sample space.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofInside
public import TetrominoDeposition.Sh.UprightInteriorProofClose
public import TetrominoDeposition.Sh.UprightInteriorProofCosts
public import TetrominoDeposition.Sh.UprightInteriorProofIntervals
public import TetrominoDeposition.Sh.UprightDiameter.BinsClosure
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.LineInput.Closure
public import TetrominoDeposition.Cell.PowerReturnMove

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ)

open Graphical (Counts Clocks)
open Variables (Scales)
open Sh (full)
open Sh.Upright.Trace.Meet (axis_support edge_clocks)

universe u

/-- A concrete line is a sample of two independent halves. The same
measure controls the midpoint sets, close pairs and priced cylinders. -/
lemma fixed {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (paths : Sh.UprightPaths.{u})
    {S : Scales} {g : ℝ → ℝ} (hg : Dual.Standing S g)
    (htail : Sh.Upright.FixedTails.{u} (g 0) S.B)
    (hc : Sh.Upright.SlabCosts.{u} S g) (hi : Sh.Upright.Intervals.{u} S (g 0))
    (hb : Sh.Upright.Bands.Estimate.{u} S (g 0))
    (hl : Sh.Upright.Priced.PairLayers.{u} S) :
    let μ := BarBand.law P N
    Cover μ S ∧ Separation μ S ∧ CloseLimit μ S (g 0) ∧ Inside μ S := by
  have hcl : MarkedClocks 1 P N (fun _ => full) := edge_clocks hn
  have grids := BarBand.grids hn
  let D : Data (Ω × Ω) := {
    law := P.prod P
    prob := inferInstance
    read := Sh.Upright.Slab.two N
    meas := grids.pres.measurable
    vel := g
    S := S
    physical := hg.physical
    clocks := clockLawSupply axisShift 1 Ω P N _ hcl
    bins := Sh.Upright.Priced.binsFromTails Sh.Upright.Priced.transport
      paths S g hg.physical htail Ω P N hn
    support := axis_support hn
    cut := fun X _ => CuttingPlanarity.cutting X }
  have hμ : D.μ = BarBand.law P N := grids.pres.map_eq
  have hq : Quiet D := quiet_line hcl
  have hs : SpatialLaw D.μ := hμ.symm ▸ spatial_law hcl
  have hsp : SpacingTransfer D.μ D.v := hμ.symm ▸ comparison hn (g 0)
  have hcent : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K :=
    fun _ hK => centered_layers D hs hn hμ hl hK
  have hp : PairControl D.law D.read D.S D.v := pairControl hn paths hg.physical hi
  have hm := middle_cover D (band_light D hn hμ hb) hp hcent
  have hy := separation D hs hm
  have hz := close_limit D hy hsp hq hs
  dsimp only
  rw [← hμ]
  exact ⟨hm,hy,hz,inside D hq (exterior_test D) hp (costs hn paths hg hc) hz hcent⟩

/-- All models of the full-mark clocks have the same stored product law.
This equality is used after choosing constants, at arbitrary model size. -/
lemma same_law {Ω : Type*} {V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure V} [IsProbabilityMeasure Q]
    {N : Ω → Counts} {M : V → Counts} (hn : Clocks P N) (hm : Clocks Q M) :
    BarBand.law P N = BarBand.law Q M := by
  have he : P.map (Cell.stored N (fun _ => full)) = Q.map (Cell.stored M (fun _ => full)) :=
    ((Cell.Return.field_law (edge_clocks hn) (edge_clocks hm)).comp Cell.store_meas).map_eq
  unfold BarBand.law
  rw [he]

end TetrominoDeposition.Shells.Interior.BarIn
