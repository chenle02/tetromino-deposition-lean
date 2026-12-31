/-
Le Chen. Assembly of the exchange table: the inputs at one physical scale. The moments of the
flat interface and the increment weights at a fraction, then the tails, the directions and the
shortfall at every physical scale of the common velocity. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Endgame.TtOrderThreeClosure
public import TetrominoDeposition.Endgame.TtOrderLeavesEarly
public import TetrominoDeposition.Cell.PhysicalScaleOf
public import TetrominoDeposition.Cell.IncrementSupplyClosure
public import TetrominoDeposition.Cell.ShortfallSupplyClosure
public import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Endgame

open Cell Graphical Ages

universe u

/-- The flat spatial moments, the increment weights and the increment prices, from the saving
on a band of slopes. -/
theorem moments_weights (α : unitInterval) (hα : 0 < (α:ℝ)) (h5 : Ages.SavingBand.{u} α) :
    FlatSpatialMoments.{u} α ∧ IncrementWeights.{u} α ∧ IncrementPrices.{u} α := by
  obtain ⟨ps,lc⟩ := slopes_cover α hα h5
  have sr := site_recovery α hα ps lc
  obtain ⟨pc,ll,ip⟩ := contacts_prices α hα ps lc
  have rd : RedrawCost.{u} α := Competition.redrawCost_of_range α (rangeFromCover α hα lc)
  have ec : EndContacts.{u} α :=
    endContactsSupply α hα (fixedCountFromRecursion α hα (fixedRecoverySupply α hα sr))
  have lr : LateContactRecursion.{u} α :=
    lateRecoverySupply α hα (lateChangeSupply α hα rd (lateReturnSupply α hα ll))
  exact ⟨flat_moments α hα pc sr ll lc,
    incrementSupply α hα pc (pairedContacts α hα pc ec lr) (roughFromCover α hα lc),ip⟩

/-- The estimates at one physical scale of the common velocity. -/
theorem scale_inputs (α : unitInterval) (hα : 0 < (α:ℝ)) (fm : FlatSpatialMoments.{u} α)
    (ip : IncrementPrices.{u} α) (h6 : ZeroSlopeSaving.{u} α) {S : Shells.Variables.Scales}
    {v : ℝ → ℝ} (cv : CommonVelocityOn.{u} α v) (ph : S.Physical v) :
    FixedTailBounds.{u} α v S.B ∧ TwoProfileBounds.{u} α S.B ∧
      Ring.Join.Directions.{u} α (v 0) S.B ∧ ShortfallInputs.{u} α S.B := by
  have sp : PhysicalScaleProps v S.B :=
    common_scale_props cv (Speed.strictSpeedGainSupply.{u} α hα v cv) ph
  obtain ⟨ν,σ,-,af,hr⟩ := commonRoughness commonStationary α hα
  have sr : StationaryRoughness.{u} α (v 0) σ := hr v cv fm (incrementSaveSupply α hα h6) ip
  obtain ⟨pt,pa⟩ := pathTest α hα
  have cs := centeredScoresSupply α hα
  have ml := fixedMeetLowerSupply α
  obtain ⟨-,ft,tp,-,-⟩ := commonBounds α hα fm cs pa ml v S.B cv sp σ sr
  have co := commonOrder α hα fm cs pa ml v S.B cv sp σ sr
  exact ⟨ft,tp,co.1.2.1,shortfallSupply α v S.B hα sp.2.2.2.1 ft.1 tp fm⟩

end TetrominoDeposition.Endgame
