/-
Le Chen. Counting marked lists with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsUnion
public import TetrominoDeposition.Cell.StripListsChoose

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

open StripLists

universe v

/-- The count precedes the probability bound for deterministic lists. -/
theorem stripListBound : StripLists.{v} := by
  intro n j K L
  obtain ⟨hf,hc⟩ := StripLists.count n j K L
  refine ⟨hf,hc,?_⟩
  intro Ω _ P _ M p hp hm hb
  obtain ⟨he,h⟩ := StripLists.union_bound hf hm hb
  refine ⟨he,h.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
    (pow_nonneg hp (j+1))
  simpa only [Nat.cast_add,Nat.cast_one] using
    ht.trans (StripLists.list_rate (Nat.succ_pos j) hp)

end TetrominoDeposition.Cell
