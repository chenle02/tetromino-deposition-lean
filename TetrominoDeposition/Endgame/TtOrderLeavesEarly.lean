/-
Le Chen. Assembly, proof, first part: from the six inputs at α to the
flat spatial moments, one common velocity and scale, the stationary law,
the early bounds and a physical scale with the same B.
-/
module

public import TetrominoDeposition.Endgame.TtOrderLeavesTarget
public import TetrominoDeposition.Ages.CellAgesClosure
public import TetrominoDeposition.Ages.SpeedInputClosure
public import TetrominoDeposition.Cell.PriceSlopesClosure
public import TetrominoDeposition.Cell.SpatialComparisonClosure
public import TetrominoDeposition.Cell.CoverClosure
public import TetrominoDeposition.Cell.BondClosure
public import TetrominoDeposition.Cell.RoughClosure
public import TetrominoDeposition.Cell.FixedRecoveryClosure
public import TetrominoDeposition.Cell.FixedCountClosure
public import TetrominoDeposition.Cell.PairedContactsEndClosure
public import TetrominoDeposition.Cell.LateReturnClosure
public import TetrominoDeposition.Cell.LateChangeClosure
public import TetrominoDeposition.Cell.LateRecoveryClosure
public import TetrominoDeposition.Cell.PairedContactsClosure
public import TetrominoDeposition.Cell.FlatSpatialClosure
public import TetrominoDeposition.Cell.CommonScaleClosure
public import TetrominoDeposition.Cell.IncrementSaveClosure
public import TetrominoDeposition.Cell.CommonStationaryClosure
public import TetrominoDeposition.Cell.CommonRoughnessClosure
public import TetrominoDeposition.Cell.PathTestSupply
public import TetrominoDeposition.Cell.CenteredScores.Closure
public import TetrominoDeposition.Cell.FixedMeetLower.Closure
public import TetrominoDeposition.Cell.CommonBoundsClosure
public import TetrominoDeposition.Cell.PhysicalModulusClosure
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Closure
public import TetrominoDeposition.Cell.CommonOrderClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Endgame

open Cell Graphical Ages

universe u

/-- The price slopes and the local cover, from the cell ages and the saving
on a band of slopes. -/
theorem slopes_cover (α : unitInterval) (hα : 0 < (α:ℝ)) (h5 : Ages.SavingBand.{u} α) :
    PriceSlopes.{u} α ∧ LocalCover.{u} α := by
  have ps : PriceSlopes.{u} α :=
    priceSlopesSupply α hα (Ages.speedInputSupply α hα (Ages.cellAgesSupply α hα) h5)
  exact ⟨ps, coverFromComparison α hα ps (comparisonSupply α hα)⟩

/-- The flat spatial moments, from the four contact inputs of F01. -/
theorem flat_moments (α : unitInterval) (hα : 0 < (α:ℝ))
    (h1 : PricedContacts.{u} α) (h2 : FixedSiteRecovery.{u} α) (h3 : LateReplacement.{u} α)
    (lc : LocalCover.{u} α) : FlatSpatialMoments.{u} α := by
  have rd : RedrawCost.{u} α := Competition.redrawCost_of_range α (rangeFromCover α hα lc)
  have ec : EndContacts.{u} α :=
    endContactsSupply α hα (fixedCountFromRecursion α hα (fixedRecoverySupply α hα h2))
  have lr : LateContactRecursion.{u} α :=
    lateRecoverySupply α hα (lateChangeSupply α hα rd (lateReturnSupply α hα h3))
  exact flatSpatialFromContacts α hα h1 (pairedContacts α hα h1 ec lr)
    (roughFromCover α hα lc) (bondFromCover α hα lc)

/-- One common velocity and scale, the stationary law with its roughness,
the early bounds, and a physical scale with the same B. -/
theorem common_scale (α : unitInterval) (hα : 0 < (α:ℝ)) (fm : FlatSpatialMoments.{u} α)
    (h4 : IncrementPrices.{u} α) (h6 : ZeroSlopeSaving.{u} α) :
    ∃ (v B : ℝ → ℝ) (ν σ : Measure (Profile ℝ)) (S : Shells.Variables.Scales),
      CommonVelocityOn.{u} α v ∧ PhysicalScaleProps v B ∧ S.B = B ∧ S.Physical v ∧
      (AtFraction.{u} α fun X =>
        X.FlatLimit ν ∧ X.Invariant ν ∧ physicalLaw X ν = σ ∧ StationaryPhysical X ν) ∧
      StationaryRoughness.{u} α (v 0) σ ∧ PhysicalPathTest.{u} α ∧
      FixedTailBounds.{u} α v B ∧ TwoProfileBounds.{u} α B ∧ LowerRatio B ∧
      Ring.Join.Directions.{u} α (v 0) B := by
  obtain ⟨v, B, cv, -, sp⟩ := commonScale α hα
  obtain ⟨ν, σ, -, af, hr⟩ := commonRoughness commonStationary α hα
  have sr : StationaryRoughness.{u} α (v 0) σ := hr v cv fm (incrementSaveSupply α hα h6) h4
  obtain ⟨pt, pa⟩ := pathTest α hα
  have cs := centeredScoresSupply α hα
  have ml := fixedMeetLowerSupply α
  obtain ⟨-, ft, tp, ss, lr⟩ := commonBounds α hα fm cs pa ml v B cv sp σ sr
  have sd : StrictDrop B := physicalStrictDrop physicalModulus α hα v B sp ft ss fm
  have co := commonOrder α hα fm cs pa ml v B cv sp σ sr
  obtain ⟨⟨S, hS, ph⟩, -⟩ := co.2 sd
  exact ⟨v, B, ν, σ, S, cv, sp, hS, ph, af, sr, pt, ft, tp, lr, co.1.2.1⟩

/-- A lower ratio of the scale gives a power lower bound. -/
theorem power_lower {v B : ℝ → ℝ} (sp : PhysicalScaleProps v B) (lr : LowerRatio B) :
    ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ B t := by
  obtain ⟨a, c, t₀, ha, hc, ht₀, h⟩ := lr
  have h0 : 0 < t₀ := by linarith
  have hB : 0 < B t₀ := sp.1 t₀ h0
  have hp : 0 < t₀ ^ a := Real.rpow_pos_of_pos h0 a
  refine ⟨a, c * B t₀ / t₀ ^ a, t₀, ha, div_pos (mul_pos hc hB) hp, fun t ht => ?_⟩
  have h1 := h t₀ t le_rfl ht
  rw [Real.div_rpow (by linarith) h0.le, le_div_iff₀ hB] at h1
  calc c * B t₀ / t₀ ^ a * t ^ a = c * (t ^ a / t₀ ^ a) * B t₀ := by field_simp
    _ ≤ B t := h1

end TetrominoDeposition.Endgame
