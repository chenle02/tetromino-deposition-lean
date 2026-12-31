/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ActualChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def moveScore (g : Mark) (f : Profile ℝ) (c : ℤ) :=
  f c + (weight g 0 c : ℝ)

def Ranked (g : Mark) (f : Profile ℝ) (i : ℤ) (stay right : Bool) : Prop :=
  i ∈ readers g ∧
  moveScore g f i = realStep g 0 f ∧
  ∀ c ∈ readers g, moveScore g f c ≤ moveScore g f i ∧
    (moveScore g f c = moveScore g f i → stay = false →
      (right = true → c ≤ i) ∧ (right = false → i ≤ c))

lemma move_ranked {E S R : Bool} {f v : Profile ℝ}
    (h : ∀ i ∈ readers (cell E), v i = f i) :
    Ranked (cell E) f (bestMove E S R v) S R := by
  have he (i) (hi : i ∈ readers (cell E)) : moveScore (cell E) f i = winsRow v i := by
    rw [moveScore,←h i hi,real_cell_score E v hi]
  have hm := best_legal E S R v
  have hb (i) (hi : i ∈ readers (cell E)) :=
    (row_priority E S R v hi).1
  refine ⟨hm,?_,?_⟩
  · have hs := real_row (g:=cell E) (j:=0) (by simp [(cell_data _).1]) f
    apply le_antisymm (hs.2 (mem_image_of_mem _ hm))
    obtain ⟨i,hi,eq⟩ := hs.1
    rw [←eq]
    exact (he i hi).le.trans ((hb i hi).trans_eq (he _ hm).symm)
  · intro i hi
    rw [he i hi,he _ hm]
    exact row_priority E S R v hi

end TetrominoDeposition.Cell
