/-
Le Chen. Reduced, proof: `ttOrderThree: TtOrderThree`. The four inputs of `TtOrder` that
are dropped follow from the price slopes and the local cover through the power inputs: F10,
the slab package and F13c.
-/
module

public import TetrominoDeposition.Endgame.TtOrderThreeTarget
public import TetrominoDeposition.Endgame.TtOrderSixClosure
public import TetrominoDeposition.Cell.SlabClosure
public import TetrominoDeposition.Cell.PricesPowerClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Endgame

open Cell

universe u

/-- The priced contacts, the late replacement and the increment prices from
the price slopes and the local cover. One rate serves all the power inputs. -/
theorem contacts_prices (α : unitInterval) (hα : 0 < (α:ℝ)) (ps : PriceSlopes.{u} α)
    (lc : LocalCover.{u} α) :
    PricedContacts.{u} α ∧ LateReplacement.{u} α ∧ IncrementPrices.{u} α := by
  have seg : PowerSegment.{u} α := segmentFromCover α hα ps lc
  have conn : PowerConnection.{u} α := connectionFromSegment α hα seg
  obtain ⟨I, hI, hB, hD⟩ := powerRate α hα seg
  have hR : PowerReturn.{u} α I := returnFromRate α hα powerDisjoint twoRouteDisjointCert I hI
  obtain ⟨pc, ip⟩ := pricesFromPower α hα ps seg conn I hI hB hD hR
  exact ⟨pc, late_replacement hα ps lc seg conn hI hB hD hR, ip⟩

/-- T01, reduced. T:tt-order at a positive fraction from three inputs. -/
theorem ttOrderThree : TtOrderThree.{u} := by
  intro α hα h5 h6 h7
  obtain ⟨ps, lc⟩ := slopes_cover α hα h5
  obtain ⟨pc, lr, ip⟩ := contacts_prices α hα ps lc
  exact ttOrderSix α hα pc lr ip h5 h6 h7

end TetrominoDeposition.Endgame
