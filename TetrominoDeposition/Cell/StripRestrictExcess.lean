/-
Le Chen. Restriction of retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRestrictTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripRestrict

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A F E : Set Ω} {w D : Ω → ℝ} {B S R π C : ℝ}

/-- Charge the excess only on changes that exceed the clipping scale. -/
lemma excess (hB : 0 ≤ B) (hd : Integrable D P) (hx : excessMoments P D B R π C S) :
    (∫ ω, max (|D ω| - B) 0 ∂P) ≤ C*R^(-(8000:ℝ))*S*π := by
  let U := {ω | B < |D ω|}
  have hu : NullMeasurableSet U P :=
    nullMeasurableSet_lt aemeasurable_const hd.abs.aemeasurable
  have hi : Integrable (fun ω => max (|D ω| - B) 0) P :=
    (hd.abs.sub (integrable_const B)).sup (integrable_const 0)
  have h : (∫ ω, max (|D ω| - B) 0 ∂P) ≤ ∫ ω, U.indicator (fun x => |D x|) ω ∂P := by
    refine integral_mono hi (hd.abs.indicator₀ hu) ?_
    intro ω
    by_cases hω : ω ∈ U
    · rw [indicator_of_mem hω]
      exact max_le (sub_le_self _ hB) (abs_nonneg _)
    · rw [indicator_of_notMem hω]
      exact max_le (sub_nonpos.mpr (le_of_not_gt hω)) le_rfl
  rw [integral_indicator₀ hu] at h
  exact h.trans hx.2.2

end StripRestrict

end TetrominoDeposition.Cell
