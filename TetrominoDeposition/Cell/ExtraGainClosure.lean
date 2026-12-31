/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PrefixPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

theorem extraGain : ExtraGain := by
  intro y hy u b w i e v W p q h H x r hu hxr hr hz hp hq hw
  have eδ : x+(r-x) = r := by ring
  have hδ : 0 ≤ r-x := sub_nonneg.mpr hxr
  have h₁ : r-x < 1 := (sub_lt_iff_lt_add').mpr hr
  have g : Optimal p (readRow (i,e) (suffixHeight u v)) x (x+(r-x)) := by
    rw [eδ]
    exact prefix_optimal hy u b w v i e
  have hc := firstShared y hy (b-u*y) w i e (suffixHeight u v) x (r-x) hδ h₁
    g.left g.right (by rw [eδ]; exact hp) (by rw [eδ]; exact hq)
  obtain ⟨d,hd,ht⟩ := available_gain hδ g hc hw
  rw [eδ] at hd ht
  refine ⟨max_eq_right hxr,payment W b hu hz hd ?_⟩
  rw [show W = w ++ (some i,e) :: v from rfl,List.foldl_append,List.foldl_cons]
  exact ht

end TetrominoDeposition.Cell
