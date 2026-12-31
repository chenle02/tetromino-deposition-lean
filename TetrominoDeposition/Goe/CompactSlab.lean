/-
Le Chen. T:goe-flat, L:goe-compact, step 1: the cost comparison, the intervals of ordinary paths and
b(t)³ ≍ t hold on every marked clock space, at one scale of the speed of the book. Book, Chapter 18
(the use of P:tt-cost and L:tt-ordinary).
-/
module

public import TetrominoDeposition.Goe.CompactTarget
import TetrominoDeposition.Goe.ConstantsSpeed
import TetrominoDeposition.Endgame.Table.Scale
import TetrominoDeposition.Shells.LineData
import TetrominoDeposition.Cell.PowerUsesClosure
import TetrominoDeposition.Cell.Edge.Proof

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Goe

open Shells

universe u

/-- Step 1 for L:goe-compact. -/
theorem slabInputs : SlabInputsSupply.{u} := by
  intro α hα v hv Ω _ P _ N B hm
  have h6 := Cell.zeroSlopeSaving.{u} Cell.Edge.edgeChord α hα
  obtain ⟨fm, -, ip⟩ := Endgame.moments_weights.{u} α hα
    (Cell.savingBand.{u} Cell.Edge.edgeChord α hα)
  obtain ⟨w, B₁, ν, σ, S, cv, sp, hS, ph, -⟩ := Endgame.common_scale α hα fm ip h6
  obtain rfl := physicalSpeed_unique hv (physicalSpeed_of hα cv)
  obtain ⟨ft, tp, dir, -⟩ := Endgame.scale_inputs α hα fm ip h6 cv ph
  obtain ⟨c, C, t₀, hc, -, h3⟩ := cube_order sp (quadratic_gain hα hv)
  have e : Cell.velocity P N (Cell.marks ∘ B) = v := cv Ω P N B hm
  subst e
  have slab := Costs.costSupply lineInput axisShift Ring.joins Cell.scoreDeficit historyJoin
    Tilted.tilted Diameter.physicalBins Dual.dualStanding Dual.deterministicDual α hα _ cv S ph
    ft dir Ω P N B hm
  have inner := slab.interior hm ph
  obtain ⟨ord, -⟩ := ordinarySupply α hα Ω P N B hm S ph inner
  exact ⟨S, ph, inner, ord, c, C, hc, eventually_atTop.2 ⟨t₀, fun t ht => hS ▸ h3 t ht⟩⟩

end TetrominoDeposition.Goe
