/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ReflectRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {s t : Time} {x y i j q : ℤ}
  {w : Set Time} {cs : List ℤ} {u : ℝ} {side : EndFixed}

lemma reflect_passage (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) :
    passage (reflectCounts n) (marks (reflectBits b)) s t x y =
      passage n (marks b) s t (-x) (-y) := by
  have he := reflect_weights n b s t x y
  unfold passage
  split <;> split <;> grind

lemma reflect_choice {v : Window} :
    (i,q) ∈ choices (reflectCounts n) (marks (reflectBits b)) x v side ↔
      (-i,q) ∈ choices n (marks b) (-x) v side := by
  cases side <;> simp [choices,reflect_passage,EndFixed.start,EndFixed.finish,add_comm]

lemma reflect_pay (side : EndFixed) (u : ℝ) (i q : ℤ) :
    pay side u (i,q) = pay side (-u) (-i,q) := by
  cases side <;> simp [pay,EndFixed.start,EndFixed.finish]

theorem cell_reflection : CellReflection := by
  intro n b w
  refine ⟨reflect_passage _ _ _ _,?_⟩
  intro z side u
  unfold lineScore
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨⟨i,q⟩,hi,rfl⟩
    exact ⟨(-i,q),reflect_choice.mp hi,(reflect_pay _ _ _ _).symm⟩
  · rintro ⟨⟨i,q⟩,hi,rfl⟩
    refine ⟨(-i,q),reflect_choice.mpr (by simpa only [neg_neg]),?_⟩
    simpa only [neg_neg] using reflect_pay side u (-i) q

end TetrominoDeposition.Cell
