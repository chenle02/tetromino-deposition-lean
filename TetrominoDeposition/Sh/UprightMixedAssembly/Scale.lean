/-
Le Chen. T:sh-order, P:sh-bar-order, E:sh-bar-order-I15. Book, Chapter 20. Use the exact
physical root from I9 for the I10 scales and the I15 comparison.
-/
module

public import TetrominoDeposition.Sh.UprightInverseTarget
public import TetrominoDeposition.Sh.UprightPathsProof
public import TetrominoDeposition.Sh.UprightRatiosProof
public import TetrominoDeposition.Sh.UprightMixedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.MixedAssembly

open Shells.Variables (Scales)

universe u

/-- The witnesses chosen before the cut estimates. Every scale-dependent
field uses the same function S.B, including at times below the cutoff. -/
structure ScaleData where
  g : ℝ → ℝ
  S : Scales
  speed : Upright.Speed.{u} g
  root : Cell.PhysicalScaleProps g S.B
  physical : S.Physical g
  tails : FixedTails.{u} (g 0) S.B
  steering : Steering.{u} (g 0) S.B
  gradient : Inverse.Gradient.{u} S.B
  preliminary : Preliminary.{u} S.B

/-- I10b may increase the cutoff. Its equality of functions transfers
all four I9 estimates to the resulting scale. -/
def scales (flat : FlatMoments.{u}) (inv : UprightInverse.{u}) : ScaleData.{u} :=
  Classical.choice (by
    obtain ⟨g, hg, ⟨_, B, hB⟩, _, estimates⟩ := inv
    obtain ⟨tails, steer, grad, prelim⟩ := estimates B hB
    obtain ⟨S, hSB, _, ph, _⟩ :=
      (uprightRatios uprightPaths g B hg flat hB tails prelim).2 1
    subst B
    exact ⟨⟨g, S, hg, hB, ph, tails, steer, grad, prelim⟩⟩)

/-- I9 writes the stationary gradient first. I15b puts the flat bond
first on the very same product space. -/
theorem bondComparison {B : ℝ → ℝ} (grad : Inverse.Gradient.{u} B)
    {ν : Gaussian.Law} (att : Equilibrium.Attains.{u} 0 ν)
    (past : Tilts.CommonPast.{u} 0 ν) : BondComparison.{u} B ν := by
  obtain ⟨C, t₀, hC, ht₀, h⟩ := grad
  refine ⟨C, t₀, hC, ht₀, ?_⟩
  intro Ω _ P _ N hn t ht
  simpa only [abs_sub_comm] using (h ν att past Ω P N hn t ht).2

/-- Specialize the common-past law to zero before identifying it with
the law supplied by the consumer of the mixed estimate. -/
theorem zeroWitness (z : Tilts.NearZero.{u}) {B : ℝ → ℝ} (grad : Inverse.Gradient.{u} B) :
    ∃ ν : Gaussian.Law, Equilibrium.Attains.{u} 0 ν ∧ Tilts.CommonPast.{u} 0 ν ∧
      BondComparison.{u} B ν := by
  obtain ⟨a, _, _, _, _, ha, _, _, _, _, _, laws⟩ := z
  obtain ⟨ν, att, _, past⟩ := laws 0 (by simpa only [abs_zero] using ha.le)
  exact ⟨ν, att, past, bondComparison grad att past⟩

end TetrominoDeposition.Sh.Upright.MixedAssembly
