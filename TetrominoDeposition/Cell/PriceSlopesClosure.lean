/-
Le Chen. Physical bounds and separated secants from a common speed estimate. Book, Chapters 14
and 15.
-/
module

public import TetrominoDeposition.Cell.PriceSlopesTarget
public import TetrominoDeposition.Ages.ScoreSupplyTestClosure
public import TetrominoDeposition.Ages.AgeInputSupplyProof
public import TetrominoDeposition.Ages.AgeProof
public import TetrominoDeposition.Ages.FlatInputClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

/-- Use the given band and exponent in the age estimates. The physical bounds
and secants come from one cap, with the same C, p and c for all diagrams. -/
theorem priceSlopesSupply : PriceSlopesSupply.{u} := by
  intro α hα speed
  obtain ⟨a, ha, γ, hγ, C₀, hC₀, hs⟩ := speed
  have tests := Ages.testSupply.{u} α hα a ha
  have ages := Ages.ageInputSupply.{u} α hα a ha γ hγ C₀ hC₀ tests hs
  obtain ⟨cap, _, _, applyFlat⟩ := Ages.conditionalAges.{u} α hα a ha γ hγ ages
  have flat : Ages.FlatResults.{u} α a γ cap := applyFlat (Ages.flatInputs.{u} α hα)
  obtain ⟨_, _, _, _, p, c, C, _, _, _, _, hp, hc, hC, joint⟩ := flat
  refine ⟨a, γ, C, p, c, ha.1, hγ, hC, hp, hc, ?_⟩
  intro Ω _ X hX
  exact (joint Ω X hX).2.2.2

end TetrominoDeposition.Cell
