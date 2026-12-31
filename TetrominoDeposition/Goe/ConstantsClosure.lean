/-
Le Chen. The constants of T:goe-flat, proved on clock spaces in `Type`: D and Λ exist, are
positive and are determined by the fraction. Book, Chapters 1 and 18.
-/
module

public import TetrominoDeposition.Goe.ConstantsCore
public import TetrominoDeposition.Endgame.MainTheorems

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Goe

open Cell Endgame

universe u

/-- **The export**, on clock spaces in `Type`. -/
theorem lineConstants : LineConstantsTarget.{0} := by
  intro α hα
  have h5 := savingBand.{0} Edge.edgeChord α hα
  obtain ⟨ps, lc⟩ := slopes_cover α hα h5
  obtain ⟨pc, lr, ip⟩ := contacts_prices α hα ps lc
  exact lineConstants_of α hα pc (site_recovery α hα ps lc) lr ip h5
    (zeroSlopeSaving Edge.edgeChord α hα) (Integration.table Exchange.priceIdentitySupply α hα)

/-- The export gives the statement of the book, at every universe. -/
theorem bookOfExport : BookOfExport.{u} := by
  intro h α hα
  obtain ⟨hi, v, B, σ, hσ, D, Λ, hb, -⟩ := h α hα
  exact ⟨hi, v, B, σ, hσ, D, Λ, hb⟩

/-- **The constants, as in the book**, on clock spaces in `Type`. -/
theorem bookConstants : BookConstantsTarget.{0} := bookOfExport lineConstants

end TetrominoDeposition.Goe
