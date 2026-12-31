/-
Le Chen. Proof. T:tt-order at one fraction from the three supplies on one reference
clock space: `responseOrder` (T02) for the two orders and `Cell.flatConstruction` for the
clocks and the flat solution.
-/
module

public import TetrominoDeposition.Endgame.TtOrderTarget
public import TetrominoDeposition.Endgame.ResponseOrderClosure
public import TetrominoDeposition.Cell.FlatClosure

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

/-- Clocks at α and a flat solution on every marked clock space. -/
theorem flat_exists (α : unitInterval) :
    InputsExist.{u} α ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∃ H : Ω → ℤ → Time → ℕ, FlatSolution P N M H := by
  obtain ⟨-, ⟨U, hU⟩, h⟩ := flatConstruction.{u}
  refine ⟨(h α).1, fun Ω _ P _ N M hm => ?_⟩
  exact ⟨_, ((h α).2 Ω P N M hm).2.2 U hU |>.1⟩

theorem ttOrderFromSupplies : TtOrderFromSupplies.{u} := by
  intro α ha S v phys tails profiles hs
  obtain ⟨Ω, _, P, N, M, g, ν, d, ε, e, hd, hε, he, curv, ⟨hX, hX', cmp⟩,
    rp, rq, fresh, far⟩ := hs
  have ro := responseOrder.{u,u} α ha S v phys tails profiles Ω P
    (lineData v S.B N M) rfl ν d hd curv ε e hε he _ _ _ _ cmp rp rq fresh far
  exact ⟨(flat_exists α).1, (flat_exists α).2, ro.1, ro.2⟩

end TetrominoDeposition.Endgame
