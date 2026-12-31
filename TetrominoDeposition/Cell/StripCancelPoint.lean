/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G J L D : Ω → ℝ} {E : Set Ω} {B : ℝ}

/-- An avoiding maximizer gives exact equality after flooring. -/
lemma strip_residual {g j m B : ℝ} {e : Prop}
    (hl : m - B ≤ j) (hu : j ≤ max (m - B) g)
    (he : ¬ e → j = max (m - B) g) :
    let d := max (|g - m| - B) 0
    (0 < g - j → e) ∧ max (g - j - 2*B) 0 ≤ d ∧ max (j - g) 0 ≤ d := by
  intro d
  refine ⟨fun h => ?_,max_le ?_ (le_max_right _ _),max_le ?_ (le_max_right _ _)⟩
  · by_contra h'
    exact (sub_pos.mp h).not_ge ((le_max_right _ _).trans_eq (he h').symm)
  · apply le_trans _ (le_max_left _ _)
    linarith only [hl,le_abs_self (g-m)]
  rcases le_max_iff.mp hu with h|h
  · apply le_trans _ (le_max_left _ _)
    linarith only [h,neg_le_abs (g-m)]
  exact (sub_nonpos.mpr h).trans (le_max_right _ _)

lemma strip_floor_abs {g j d : ℝ} (hl : d ≤ j) (hu : j ≤ max d g) :
    |j| ≤ |d| + |g| := by
  refine abs_le.mpr ⟨?_,hu.trans (max_le ?_ ?_)⟩
  · linarith only [hl,neg_le_abs d,abs_nonneg g]
  · exact (le_abs_self d).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact (le_abs_self g).trans (le_add_of_nonneg_left (abs_nonneg _))

end Chord

end TetrominoDeposition.Cell
