/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofUniversal

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh

open Shells Shells.Variables

universe u

/-- BAR2 V.3 on the same scales and the same normalized payment as I10j
band weights. I11a intervals are used at cutoff one eighth of the slab. -/
theorem Upright.Cylinder.of_intervals (paths : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ}
    (hg : Dual.Standing S g) (ht : Upright.FixedTails.{u} (g 0) S.B)
    (hc : Upright.SlabCosts.{u} S g) (hi : Upright.Intervals.{u} S (g 0))
    (hb : Upright.Bands.Estimate.{u} S (g 0)) (hl : Upright.Priced.PairLayers.{u} S) :
    Upright.Cylinder.Cover.{u} S ∧ Upright.Cylinder.Separation.{u} S ∧
      Upright.Cylinder.CloseLimit.{u} S (g 0) ∧ Upright.Cylinder.Inside.{u} S :=
  Interior.BarIn.fromRealizations (fun _ _ _ _ _ hn =>
    Interior.BarIn.fixed hn paths hg ht hc hi hb hl)

/-- The interface keeps OneScale and SupportBounds. The proof uses the supplied interval, slab and
diameter estimates directly. -/
theorem uprightInterior : UprightInterior.{u} := by
  intro paths S g hS hspeed htail _ _ hcost hint hband hlayers
  exact Upright.Cylinder.of_intervals paths ⟨hS,hspeed.1,hspeed.2.1⟩ htail
    hcost hint hband hlayers

end TetrominoDeposition.Sh
