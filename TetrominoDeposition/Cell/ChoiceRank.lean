/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def winsRow (v : Profile ℝ) (i : ℤ) := v i + if i = 0 then 1 else 0

lemma best_legal (E S R : Bool) (v : Profile ℝ) :
    bestMove E S R v ∈ readers (cell E) := by
  cases E <;> cases R <;> simp [(cell_data _).2.1,bestMove] <;> split_ifs <;> simp <;> assumption

lemma real_cell_score (E : Bool) (v : Profile ℝ) {c : ℤ} (hc : c ∈ readers (cell E)) :
    v c + (weight (cell E) 0 c : ℝ) = winsRow v c := by
  rw [(cell_data _).2.2 c hc]
  simp [winsRow]

lemma row_priority (E S R : Bool) (v : Profile ℝ) {c : ℤ} (hc : c ∈ readers (cell E)) :
    let a := bestMove E S R v
    winsRow v c ≤ winsRow v a ∧
      (winsRow v c = winsRow v a → S = false →
        (R = true → c ≤ a) ∧ (R = false → a ≤ c)) := by
  intro a
  cases E with
  | false =>
    have he : c = 0 := by simpa [(cell_data _).2.1] using hc
    simp [a,he,bestMove]
  | true =>
    have he : c = -1 ∨ c = 0 ∨ c = 1 := by simpa [(cell_data _).2.1] using hc
    unfold a bestMove
    cases R <;> simp only [ite_true,Bool.false_eq_true,ite_false,neg_neg] <;>
      split_ifs <;> rcases he with rfl | rfl | rfl <;> simp [winsRow] <;> grind

lemma parents_legal (n : Counts) (b : Bits) (s T : Time) (h : Profile ℝ)
    (stay : Bool) (R : Bits) : Legal b (bestParents n b s T h stay R) :=
  fun _ => best_legal _ _ _ _

end TetrominoDeposition.Cell
