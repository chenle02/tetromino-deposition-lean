/-
Le Chen. The bounds before the strict drop, on one velocity, one scale and one
stationary law. An assembly of fixedTailsSupply (B05), twoProfiles (B06), scaleShortfallSupply
(B07) and physicalScaleLowerRatio (B08), in this order. The lower ratio comes last and is not
used for the other four.
-/
module

public import TetrominoDeposition.Cell.CommonBoundsTarget
public import TetrominoDeposition.Cell.FixedTailsSupplyClosure
public import TetrominoDeposition.Cell.TwoProfilesClosure
public import TetrominoDeposition.Cell.ScaleShortfallClosure
public import TetrominoDeposition.Cell.PhysicalScaleRatioClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- The path test is the first half of the physical allowance. -/
theorem physicalPathTest_of_allowance {α : unitInterval} (h : PhysicalAllowance.{u} α) :
    PhysicalPathTest.{u} α := by
  obtain ⟨η, A, c, C, hη, hA, -, -, H⟩ := h
  refine ⟨η, A, hη, hA, ?_⟩
  intro Ω _ P _ N M hm v d t h K h1 h2 h3 h4 h5
  exact (H Ω P N M hm t h K h1 h2 h3 h4 h5).1

theorem commonBounds : CommonBounds.{u} := by
  intro α hα hm hc ha hl v B hv hB σ hσ
  obtain ⟨hpos, -, -, hlim, hinv, -⟩ := id hB
  obtain ⟨hT, hF⟩ := fixedTailsSupply α hα hm hc ha hl v B hv hpos hinv hlim σ hσ
  have hP : TwoProfileBounds.{u} α B :=
    twoProfiles α hα ⟨B, 0, 0, 0, 0⟩ v σ hinv hlim (physicalPathTest_of_allowance ha) hF.1 hσ
  have hS := scaleShortfallSupply α hα v B hB hF hP hm
  exact ⟨hT, hF, hP, hS, physicalScaleLowerRatio α hα v B hB hF hS⟩

end TetrominoDeposition.Cell
