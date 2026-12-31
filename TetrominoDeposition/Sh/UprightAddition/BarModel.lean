/-
Le Chen. T:sh-order, I11c. The rate-one stored pair and its grid comparison. Book, Chapter 20.
Adapts Shells.Transfers.Proof and Sh.AnchorShells.Clocks.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Comparison
public import TetrominoDeposition.Sh.UprightAddition.Sample
public import TetrominoDeposition.Sh.UprightAddition.Quarters
public import TetrominoDeposition.Shells.Interior.GridExact
public import TetrominoDeposition.Shells.Interior.GridLaw
public import TetrominoDeposition.Shells.Interior.SpatialLaw
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Cell.CertificateClosure
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.HalfSwap

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Graphical Trace.Meet Interior

universe u
variable {Ω Λ : Type u} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Λ} [IsProbabilityMeasure R]
  {N : Ω → Counts} {M : Λ → Counts} {v : ℝ}

lemma halfLaw_eq (h : Clocks P N) (k : Clocks R M) : halfLaw P N = halfLaw R M := by
  have hf : Measurable (fun z : Counts × Cell.Bits => Cell.fieldOf z.1 z.2) :=
    Measurable.of_eval fun p => (Cell.stream_measurable p.2).eval
  exact (((Cell.input_law (edge_clocks h) (edge_clocks k)).comp hf).comp Cell.store_meas).map_eq

lemma pairLaw_eq (h : Clocks P N) (k : Clocks R M) : pairLaw P N = pairLaw R M := by
  unfold pairLaw
  rw [halfLaw_eq h k]

lemma clock_law (h : Clocks P N) : Diameter.ClockLaw (pairLaw P N) := by
  unfold pairLaw halfLaw
  rw [axis_law h]
  exact clockLawSupply.{u} axisShift 1 Ω P N _ (edge_clocks h)

/-- Comparison for the actual upright payment. The certificate grid
only sees single launches, independent of the payment of a stay. -/
lemma usage (h : Clocks P N) (hv : 0 ≤ v) :
    A3.Comparison quarters (pairLaw P N) v := by
  have hcl := edge_clocks h
  have hd : GridData (P.prod P) (sample N) (pairLaw P N) := {
    pres := (model h).pres
    reg := (axis_support h).mono fun _ hw => hw.1
    meas := grid_meas
    law := fun hab n J => grid_law hcl hab n J
    exactness := fun hab => grid_exact hcl hab }
  exact A3.uses quarters hd Cell.certificateComparison (spatial_law hcl) hv

end TetrominoDeposition.Sh.Upright.Addition
