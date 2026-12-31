/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceOffer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z : Board} {h : Profile ℝ} {i j y : ℤ} {v a : ℝ} {e : Bool}
  {n : Counts} {B : Bits} {Λ : Finset ℤ} {s t u : Time}
  {z : Key} {J : List Key} {w : Set Time}

lemma from_row (Z : Board) (h : Profile ℝ) (i : ℤ) (e : Bool) (j : ℤ) :
    ∃ k, paid Z (readRow (i,e) h) j ≤ paid (spread Z i e) h k := by
  by_cases he : j = i
  swap
  · refine ⟨j,?_⟩
    simp only [paid,readRow,he,ite_false]
    exact add_le_add (spread_floor _ _ _ _) le_rfl
  subst j
  cases e with
  | false =>
    refine ⟨i,?_⟩
    rw [paid_self]
    simp [paid,readRow]
  | true =>
    have hm : readRow (i,true) h i = max (h i+1) (max (h (i-1)) (h (i+1))) := by
      simp [readRow]
    unfold paid
    rw [hm]
    rcases max_choice (h i+1) (max (h (i-1)) (h (i+1))) with hc|hc
    · rw [hc]
      exact ⟨i,(paid_self Z h i true).ge⟩
    rw [hc]
    rcases max_choice (h (i-1)) (h (i+1)) with ht|ht
    · rw [ht]
      exact ⟨i-1,(le_max_right _ _).trans_eq (paid_neighbor Z h
        (i:=i) (j:=i-1) (Or.inl rfl)).symm⟩
    rw [ht]
    exact ⟨i+1,(le_max_right _ _).trans_eq (paid_neighbor Z h
      (i:=i) (j:=i+1) (Or.inr rfl)).symm⟩

lemma to_row (Z : Board) (h : Profile ℝ) (i : ℤ) (e : Bool) (j : ℤ) :
    ∃ k, paid (spread Z i e) h j ≤ paid Z (readRow (i,e) h) k := by
  by_cases he : j = i
  · subst j
    exact ⟨i,(paid_self Z h i e).trans_le (paid_le_row _ _ _ _)⟩
  have ht : paid Z (readRow (i,e) h) j = paid Z h j := by simp [paid,readRow,he]
  by_cases hn : e = true ∧ (j = i-1 ∨ j = i+1)
  · rcases hn with ⟨rfl,hn⟩
    rw [paid_neighbor Z h hn]
    rcases max_choice (paid Z h j) (Z i + (h j : Value)) with hc|hc
    · exact ⟨j,(hc.trans ht.symm).le⟩
    exact ⟨i,hc.trans_le (paid_step_le Z h hn)⟩
  refine ⟨j,?_⟩
  rw [ht,paid,at_other _ he (by grind)]
  exact le_rfl

end Competition

end TetrominoDeposition.Cell
