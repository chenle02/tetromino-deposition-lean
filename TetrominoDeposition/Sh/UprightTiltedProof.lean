/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. P:tt-tilted,
L:tt-uniform-tilt, L:tt-bins (Chapter 16).
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofSlabBins
public import TetrominoDeposition.Sh.UprightTiltedProofVariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

/-- The fixed-time estimates already suffice with the long connection input.
The first pair uses integer counts and the second takes real block lengths. -/
theorem four_estimates (paths : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ}
    (hS : S.Physical g) (hv : Speed.{u} g) (hF : FixedTails.{u} (g 0) S.B)
    (hd : TwoBins.{u} (g 0) S) :
    VarianceBound.{u} S g ∧ MeanLimit.{u} S g ∧
    UniformTilt.{u} S g ∧ PrescribedBins.{u} S g := by
  have hM := mean_limit paths hv hS hF hd
  have ht := tilt_bound paths hv hS hF hd
  exact ⟨variance_bound paths hv hS hF hd,hM,slab_tilt ht,slab_bins paths hS hv hF hd hM ht⟩

end TetrominoDeposition.Sh.Upright.TiltedPanel

namespace TetrominoDeposition.Sh

/-- BAR2 I10d, P:sh-bar-count III.2. The two additional hypotheses
FlatMoments and OneScale can be dropped in this step. -/
theorem uprightTilted.{u} : UprightTilted.{u} := by
  intro paths S g hS hv _ hF _ hd
  exact Upright.TiltedPanel.four_estimates paths hS hv hF hd

end TetrominoDeposition.Sh
