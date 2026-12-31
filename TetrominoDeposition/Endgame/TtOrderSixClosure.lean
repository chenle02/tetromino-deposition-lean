/-
Le Chen. Assembly, corollary, proof: `ttOrderSix : TtOrderSix`. The
recovery at a fixed site is F10's `Cell.fixedSiteRecovery`, whose power
inputs all follow from the price slopes and the local cover; then `ttOrder`.
-/
module

public import TetrominoDeposition.Endgame.TtOrderSixTarget
public import TetrominoDeposition.Endgame.TtOrderLeavesClosure
public import TetrominoDeposition.Cell.SiteRecoveryClosure
public import TetrominoDeposition.Cell.PowerSegmentClosure
public import TetrominoDeposition.Cell.PowerConnectionClosure
public import TetrominoDeposition.Cell.PowerRateClosure
public import TetrominoDeposition.Cell.PowerReturnClosure
public import TetrominoDeposition.Cell.PowerDisjointClosure
public import TetrominoDeposition.Cell.PowerDisjointConsumerClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Endgame

open Cell

universe u

/-- F10 with its power inputs discharged: the recovery at a fixed site from
the price slopes and the local cover. -/
theorem site_recovery (α : unitInterval) (hα : 0 < (α:ℝ)) (ps : PriceSlopes.{u} α)
    (lc : LocalCover.{u} α) : FixedSiteRecovery.{u} α := by
  have seg : PowerSegment.{u} α := segmentFromCover α hα ps lc
  obtain ⟨I, hI, hB, hD⟩ := powerRate α hα seg
  exact fixedSiteRecovery hα ps lc seg (connectionFromSegment α hα seg) hI hB hD
    (returnFromRate α hα powerDisjoint twoRouteDisjointCert I hI)

/-- T01, assembly, corollary. T:tt-order at a positive fraction from six inputs. -/
theorem ttOrderSix : TtOrderSix.{u} := by
  intro α hα h1 h3 h4 h5 h6 h7
  obtain ⟨ps, lc⟩ := slopes_cover α hα h5
  exact ttOrder α hα h1 (site_recovery α hα ps lc) h3 h4 h5 h6 h7

end TetrominoDeposition.Endgame
