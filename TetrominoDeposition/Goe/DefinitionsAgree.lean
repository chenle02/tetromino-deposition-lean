/-
Le Chen. T:goe-flat, common base: ReferenceTarget and JumpTarget name the same objects twice. Here
the two sets of names are identified. Nothing new is defined. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.ReferenceTarget
public import TetrominoDeposition.Goe.JumpTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Goe

/-- The two forward actions are the same. -/
theorem fullOutput_eq_forward : fullOutput = forward := rfl

/-- The two reverse actions are the same. -/
theorem reverseInput_eq_backward : reverseInput = backward := rfl

/-- `TwoSidedMotion` of JumpTarget is `LineBrownian` of ReferenceTarget at rate two. -/
theorem twoSidedMotion_iff {S : Type} [MeasurableSpace S] {Q : Measure S} {B : S → ℝ → ℝ} :
    TwoSidedMotion Q B ↔ LineBrownian Q 2 B :=
  ⟨fun h => ⟨h.measurable, h.continuous, h.pinned, h.independent, h.gaussian⟩,
    fun h => ⟨h.measurable, h.continuous, h.pinned, h.independent, h.gaussian⟩⟩

/-- A `StationaryPair` of ReferenceTarget gives the `ReversiblePair` of JumpTarget. -/
theorem reversible_of_pair {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {K : Ω → Field} (h : StationaryPair P K) {Q : Measure S}
    [IsProbabilityMeasure Q] {B : S → ℝ → ℝ} (hB : TwoSidedMotion Q B) :
    ReversiblePair P (fun h ω => step h (K ω)) Q B :=
  fun t ht _ => h t ht S Q B (twoSidedMotion_iff.1 hB)

end TetrominoDeposition.Goe
