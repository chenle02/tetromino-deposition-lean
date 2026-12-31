/-
Le Chen. P:sh-bar-count, I10 and I11, Chapter 20. One physical scale, one reader and one
choice of the insertion kernels.
-/
module

public import TetrominoDeposition.Sh.UprightMixedAssembly.Scale
public import TetrominoDeposition.Sh.UprightConnectionsProof
public import TetrominoDeposition.Sh.UprightTiltedProof
public import TetrominoDeposition.Sh.UprightSlabCostsProof
public import TetrominoDeposition.Sh.UprightRepeatProof
public import TetrominoDeposition.Sh.UprightLocalProof
public import TetrominoDeposition.Sh.UprightForceProof
public import TetrominoDeposition.Sh.UprightShellsProof
public import TetrominoDeposition.Sh.UprightDiameter.Closure
public import TetrominoDeposition.Sh.UprightExposure.Closure
public import TetrominoDeposition.Sh.UprightMeetingsClosure
public import TetrominoDeposition.Sh.UprightBandsProof
public import TetrominoDeposition.Sh.UprightInteriorProof
public import TetrominoDeposition.Sh.UprightOrdinaryProof
public import TetrominoDeposition.Sh.UprightFreeTimesClosure
public import TetrominoDeposition.Sh.UprightAdditionProof
public import TetrominoDeposition.Sh.UprightCountProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.MixedAssembly

open Shells.Variables (Scales)

universe u

/-- The reader is retained with its kernels and extraction. This makes
the same choice available to the later crossing estimates. -/
structure PathData (S : Scales) (g : ℝ → ℝ) where
  support : SupportBounds S g
  costs : SlabCosts.{u} S g
  intervals : Intervals.{u} S (g 0)
  force : ForceBounds.{u} S (g 0)
  swaps : Swaps.Estimates.{u} S (g 0)
  diameter : Priced.SmallInterval.{u} S
  common : Trace.Common.{u} S
  inside : Cylinder.Inside.{u} S
  read : Shells.Insertion.Reader
  extract : Shells.Insertion.Extraction read
  kernels : Addition.Kernels.{u} read
  shared : Addition.Shared.{u} read S (g 0)
  count : Counting.Estimate.{u} S (g 0)

/-- The two ordinary estimates enter before the force and diameter
bounds. The interior estimate uses the two-layer diameter conclusion. -/
def paths (flat : FlatMoments.{u}) {S : Scales} {g : ℝ → ℝ} (speed : Upright.Speed.{u} g)
    (ph : S.Physical g) (tails : FixedTails.{u} (g 0) S.B) (steer : Steering.{u} (g 0) S.B)
    (prelim : Preliminary.{u} S.B) : PathData.{u} S g :=
  Classical.choice (by
    have p := uprightPaths.{u}
    have hg := speed.2.2.1
    have standing : Shells.Dual.Standing S g := ⟨ph, speed.1, speed.2.1⟩
    obtain ⟨one, two⟩ := uprightConnections p g S ph steer
    obtain ⟨_, _, tilt, bins⟩ := uprightTilted p S g ph speed flat tails one two
    have costs := uprightSlabCosts p S g standing hg tails one tilt bins
    have support := (uprightOrdinary.{u}).support S g standing
    have intervals := uprightOrdinary.intervals p S g standing costs
    have repeated := uprightRepeat p S g standing hg support costs
    have swaps := uprightShells p S g standing hg support costs
    have assoc := (uprightLocal.{u}).association
    have boxes := uprightLocal.boxes p
    obtain ⟨_, _, force⟩ := uprightForce p S g ph speed flat tails prelim one support costs
      intervals repeated assoc boxes
    obtain ⟨diam, _, layers⟩ :=
      uprightDiameter p S g ph speed tails tilt bins intervals assoc boxes force
    have loss := uprightExposure.loss p S g ph speed flat tails prelim
    have freq := uprightMeetings.frequent p S g ph intervals diam loss (uprightExposure.winners p)
    have common := uprightMeetings.common p S g ph hg support costs intervals freq
    have bands := uprightBands.2 p S g ph hg tails support costs force
    obtain ⟨_, _, _, inside⟩ :=
      uprightInterior p S g ph speed tails one support costs intervals bands layers
    have free := uprightFreeTimes p S g ph hg tails one
    obtain ⟨read, extract, kernels, add⟩ := uprightAddition.{u}
    have shared := add p S g ph speed force free
    have count := uprightCount p S g ph hg read extract kernels shared
    exact ⟨⟨support, costs, intervals, force, swaps, diam, common, inside,
      read, extract, kernels, shared, count⟩⟩)

end TetrominoDeposition.Sh.Upright.MixedAssembly
