/- Le Chen. III.2, Chapter 20. Restrict the square estimates to all-true product clocks. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Square
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Uniform
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.UpperBins
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Bins
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2Target

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

/-- Keep the link supply on all realizations until both ends of a
resampled film have been estimated. -/
def LongLinks : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g → Panel.TwoBins.{u} (g 0) S

theorem uniform_estimate (hV : AnchorInverseScale.{u}) (hl : LongLinks.{u}) :
    TiltBound.{u} := by
  intro g S hg hp Ω _ P _ N hn _ D P₀ ξ hD hP hξ
  obtain ⟨C,c,K₀,r₀,hC,hc,-,-,h⟩ := Panel.tilt_bound facts (speed hg) hp
    (fixed_tails hV hg hp) (hl g S hg hp) D P₀ ξ hD hP hξ
  exact ⟨C,c,K₀,r₀,hC,hc,h Ω P N (fun _ => full) (Mix.plain_clocks hn)⟩

theorem bin_estimate (hV : AnchorInverseScale.{u}) (hl : LongLinks.{u}) :
    UpperBins.{u} := by
  intro g S hg hp Ω _ P _ N hn _ D ξ hD hξ
  have hv := speed hg
  have hF := fixed_tails hV hg hp
  have hd : Panel.TwoBins.{u} (g 0) S := hl g S hg hp
  have hm := Panel.mean_limit facts hv hp hF hd
  have hst : Dual.Standing S g := ⟨hp,hv.1,hv.2.1⟩
  obtain ⟨C,c,ν,K₀,r₀,hC,hc,hν,hK,hr,h⟩ :=
    Panel.upper_bins axisShift facts hst hv hF hm hd hD hξ
  exact ⟨C,c,ν,K₀,r₀,hC,hc,hν,hK,hr,h Ω P N (fun _ => full) (Mix.plain_clocks hn)⟩

end TetrominoDeposition.Sh.Crossing.Slab.III2
