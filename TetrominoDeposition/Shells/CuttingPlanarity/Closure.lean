/-
Le Chen. Cutting and planarity on a regular axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Continuation
public import TetrominoDeposition.Shells.CuttingPlanarity.Envelope

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells

open Graphical

open CuttingPlanarity

/-- The second conjunct of the S0 line input. Cutting includes both zero
options. Planarity compares ordinary paths on a common regular axis. -/
theorem cuttingPlanarity : ∀ X, RegularAxis X → Cutting X ∧ Planarity X := by
  intro X hX
  refine ⟨cutting X,?_⟩
  intro a b P
  refine ⟨fun _ _ hp hq hs hf => crossing hX hp hq hs hf,?_⟩
  intro right initial terminal
  exact ⟨extreme_exists hX,fun _ _ _ hp hq _ hm => continuation hp hq hm⟩

end TetrominoDeposition.Shells
