/-
Le Chen. The estimates on the stationary profile that L:goe-stationary uses: the hypotheses of
`Gaussian.ConditionalReplacement` for the law σ and the variance per step D of the constants.
The steps are those of `lineConstants_of` up to the blocks of squares, which that proof
obtains and does not keep. σ and D are determined by the fraction. Book, Chapter 18, and the
proof of P:tt-gaussian. Target: `SquaresExport`.
-/
module

public import TetrominoDeposition.Goe.StationaryTarget
public import TetrominoDeposition.Goe.ConstantsClosure
public import TetrominoDeposition.Cell.SquaresClosure

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Cell Graphical Ages Endgame

universe u

/-- The profile of one fraction with its variance per step and the averages of squares, from the
seven inputs of `Endgame.ttOrder`. -/
theorem profileSquares_of (α : unitInterval) (hα : 0 < (α : ℝ))
    (h1 : PricedContacts.{u} α) (h2 : FixedSiteRecovery.{u} α) (h3 : LateReplacement.{u} α)
    (h4 : IncrementPrices.{u} α) (h5 : Ages.SavingBand.{u} α) (h6 : ZeroSlopeSaving.{u} α)
    (h7 : ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), CommonVelocityOn.{u} α v → S.Physical v →
      ExchangeTable.{u} α (fun n : ℕ => S.W n)) :
    ∃ (σ : Gaussian.Law) (_ : IsProbabilityMeasure σ) (δ : ℝ) (D : ℝ≥0),
      FlatProfile.{u} α σ ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.ProfileInput σ ∧ Gaussian.Mixed σ δ ∧
        Gaussian.StepVariance σ δ D ∧ Gaussian.Squares σ δ D := by
  obtain ⟨-, lc⟩ := slopes_cover α hα h5
  have fm := flat_moments α hα h1 h2 h3 lc
  obtain ⟨v, B, ν₀, σ, S, cv, sp, hS, ph, af, sr, pt, ft, tp, lr, -⟩ :=
    common_scale α hα fm h4 h6
  subst hS
  -- the mixing of the flat side
  obtain ⟨I, ρ, ζ, g₀, hρ, hζ, hg, pr, mass, ue⟩ := h7 S v cv ph
  obtain ⟨β, ε₀, hβ, hε₀, fx⟩ :=
    Gaussian.flatMixedSupply α hα S v ph fm I ρ ζ g₀ hρ hζ hg pr mass ue
  -- the recent clocks
  obtain ⟨a, ha, γ, hγ, C₀, hC₀, si⟩ :=
    Ages.speedInputSupply α hα (Ages.cellAgesSupply α hα) h5
  have ai := Ages.ageInputSupply α hα a ha γ hγ C₀ hC₀ (Ages.testSupply α hα a ha) si
  have rc := recentClocksSupply α hα a ha γ hγ ai v S.B sp ft.1 lr
  -- the stationary law and its step variance
  obtain ⟨pi, -⟩ := Gaussian.profileSupply.1 α (v 0) σ sr
  have af3 : Ages.AtFraction.{u} α fun X =>
      X.FlatLimit ν₀ ∧ X.Invariant ν₀ ∧ physicalLaw X ν₀ = σ :=
    fun Ω _ X hX => ⟨(af Ω X hX).1, (af Ω X hX).2.1, (af Ω X hX).2.2.1⟩
  obtain ⟨hσ, hδ, mx⟩ := Gaussian.mixedTransfer α hα S.B β ε₀ hβ hε₀ fx rc fm ν₀ σ af3 pi
  have := hσ
  obtain ⟨hδ₀, hδ₀', mx₀, D, -, sv, -, -⟩ :=
    Gaussian.commonWalkSupply σ (min β (ε₀/3)) hδ pi mx
  -- the blocks of squares
  have gl := givenLaw α hα S v σ sp.2.2.2.2.1 sp.2.2.2.1 pt ft.1 sr
  have bc := blockCompare α hα S.B (v 0) σ sp.2.2.2.1 gl sr fm
  have sq := squareBlocks α hα v S.B σ sp (power_lower sp lr) ft sr fm bc
  exact ⟨σ, hσ, _, D, flatProfile_of hα sp.2.2.2.1 rc af3 sr, hδ₀, hδ₀', pi, mx₀, sv,
    Gaussian.squares σ _ D pi sv sq⟩

/-- **The export**, for every σ and D with the two predicates of the constants. -/
theorem squaresExport : SquaresExport := by
  intro α hα σ _ D hF hD
  have h5 := savingBand.{0} Edge.edgeChord α hα
  obtain ⟨ps, lc⟩ := slopes_cover α hα h5
  obtain ⟨pc, lr, ip⟩ := contacts_prices α hα ps lc
  obtain ⟨μ, _, δ, E, fp, h0, h1, pi, mx, sv, sq⟩ :=
    profileSquares_of α hα pc (site_recovery α hα ps lc) lr ip h5
      (zeroSlopeSaving Edge.edgeChord α hα) (Integration.table Exchange.priceIdentitySupply α hα)
  obtain rfl := flatProfile_unique hF fp
  obtain rfl : D = E := NNReal.coe_injective
    (tendsto_nhds_unique hD.2 (stepVarianceOf_of h0 pi.1 sv).2)
  exact ⟨δ, h0, h1, pi, mx, sv, sq⟩

end TetrominoDeposition.Goe
