/-
Le Chen. Range after a ring passage with arbitrary incoming heights. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Height
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Passages

variable {L : ℕ} [NeZero L] {w : List (Letter L)} {h E : ℝ}

/-- The two passage bounds control the change in the full oscillation. -/
lemma range_step (hw : Fits w) (f : Surface L) (h : ℝ) :
    peak (run w f) - low (run w f) ≤ (peak f - low f) + cost w h := by
  unfold cost
  linarith only [peak_step hw f h,low_step hw f h]

/-- On simultaneous success every output can use the same maximizing input. -/
lemma range_pairs (hw : Fits w) (f : Surface L) (ha : allPairs w h E) :
    peak (run w f) - low (run w f) ≤ 2*E := by
  linarith only [peak_step hw f h,excess_le_of_pairs ha,low_pairs hw f ha]

lemma flatRange_nonneg (w : List (Letter L)) : 0 ≤ flatRange w :=
  sub_nonneg.mpr ((low_le (run w 0) 0).trans (le_peak _ _))

lemma flatRange_le (hw : Fits w) (h : ℝ) : flatRange w ≤ cost w h := by
  have hp : peak (0 : Surface L) = 0 := by
    obtain ⟨x,hx⟩ := peak_attained (0 : Surface L)
    exact hx
  have hl : 0 ≤ low (0 : Surface L) := Finset.le_inf' _ _ fun _ _ => le_rfl
  unfold flatRange
  linarith only [range_step hw 0 h,hp,hl]

lemma flatRange_append_le (hw : Fits w) (u : List (Letter L)) (h : ℝ) :
    flatRange (u ++ w) ≤ flatRange u + cost w h := by
  unfold flatRange
  rw [run_append]
  exact range_step hw (run u 0) h

lemma flatRange_append_pairs (hw : Fits w) (u : List (Letter L)) (ha : allPairs w h E) :
    flatRange (u ++ w) ≤ 2*E := by
  unfold flatRange
  rw [run_append]
  exact range_pairs hw (run u 0) ha

open scoped Classical in
/-- In the block recursion only the old range bears the failure indicator. -/
lemma flatRange_block (hw : Fits w) (u : List (Letter L)) (h E : ℝ) :
    flatRange (u ++ w) ≤
      (@ite ℝ (¬ allPairs w h E) (Classical.propDecidable _) (flatRange u) (2*E)) + cost w h := by
  by_cases ha : allPairs w h E
  · rw [ite_eq_right (not_not.mpr ha)]
    exact (flatRange_append_pairs hw u ha).trans (le_add_of_nonneg_right (cost_nonneg w h))
  · rw [ite_eq_left ha]
    exact flatRange_append_le hw u h

end TetrominoDeposition.Ring.Passages
