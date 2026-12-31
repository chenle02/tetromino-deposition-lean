/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WordDualityTarget
public import TetrominoDeposition.Cell.Rule
public import TetrominoDeposition.Cell.RealRow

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

lemma real_at_launch (h : Profile ℝ) (i : ℤ) (e : Bool) :
    realStep (cell e) 0 (fun c => h (i+c)) = readRow (i,e) h i := by
  obtain ⟨hf,hr,hw⟩ := cell_data e
  have h₀ : (0:ℤ) ∈ footprint (cell e) := by simp [hf]
  obtain ⟨⟨c,hc,he⟩,hu⟩ := real_row h₀ (fun j => h (i+j))
  have top (j : ℤ) (hj : j ∈ readers (cell e)) :
      h (i+j) + ((if j = 0 then 1 else 0 : ℤ) : ℝ) ≤
        realStep (cell e) 0 (fun c => h (i+c)) := by
    rw [← hw j hj]
    exact hu ⟨_,hj,rfl⟩
  have hstay := top 0 (by rw [hr]; split <;> simp)
  change c ∈ readers (cell e) at hc
  dsimp only at he
  rw [hw c hc] at he
  simp only [readRow,ite_true]
  norm_num at hstay
  cases e
  · have : c = 0 := by simpa [hr] using hc
    subst c
    simpa using he.symm
  · have hleft := top (-1) (by simp [hr])
    have hright := top 1 (by simp [hr])
    norm_num [← sub_eq_add_neg] at hleft hright
    simp only [ite_true]
    refine le_antisymm ?_ (max_le hstay (max_le hleft hright))
    have hh : c = -1 ∨ c = 0 ∨ c = 1 := by simpa [hr] using hc
    rw [← he]
    rcases hh with rfl|rfl|rfl <;> norm_num [← sub_eq_add_neg]

end Competition

end TetrominoDeposition.Cell
