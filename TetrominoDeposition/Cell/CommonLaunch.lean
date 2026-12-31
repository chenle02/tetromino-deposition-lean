/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.StableMove
public import TetrominoDeposition.Cell.QuietMark

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {A : ParentHistory} {s a b : Time} {e d : Bool} {c : ℤ}

lemma compare_launch (h : rowCompare u r t O A i)
    (ho : good O.1.1) (ha : good A.1.1) (hrt : r < t)
    (h₁ : ring O.1.1 i t) (h₂ : ring A.1.1 i t)
    (he : O.1.2 (slotAt O.1.1 i t) = A.1.2 (slotAt A.1.1 i t))
    (hd : O.2 (slotAt O.1.1 i t) = A.2 (slotAt A.1.1 i t)) :
    valueCompare u r t O A i := by
  let E := A.1.2 (slotAt A.1.1 i t)
  let R := A.2 (slotAt A.1.1 i t)
  let f := priorRow u O t i
  let g := priorRow u A t i
  let x := bestMove E true R f
  let y := bestMove E true R g
  have hx := best_legal E true R f
  have hy := best_legal E true R g
  have hf : lineValue u O t i = winsRow f x := line_jump ho h₁ he u R
  have hg : lineValue u A t i = winsRow g y := line_jump ha h₂ rfl u R
  constructor
  · rw [hf,hg]
    exact (add_le_add_left (h.dom E x hx) _).trans (row_priority E true R g hx).1
  rintro (hm|hlt)
  · rw [origin_launch ho u hrt h₁,he,hd] at hm
    rw [origin_launch ha u hrt h₂]
    exact of_decide_eq_true (h.inherits E R (decide_eq_true hm))
  · rw [origin_launch ha u hrt h₂]
    have hl : f y < g y := by
      rw [hf,hg] at hlt
      exact lt_of_add_lt_add_right (((row_priority E true R f hy).1).trans_lt hlt)
    have hc : y ∈ readers (cell E) := hy
    rw [(cell_data _).2.1] at hc
    exact (h y (by split at hc <;> simp at hc <;> omega)
      (by split at hc <;> simp at hc <;> omega)).2 (Or.inr hl)

structure ExtendsLine (u : ℝ) (r T : Time) (O A : ParentHistory) : Prop where
  ordinary : good O.1.1
  faster : good A.1.1
  start : ∀ i, lineValue u O r i = lineValue u A r i
  keep : ∀ i t, t ∈ Ioc r T → ring O.1.1 i t →
    ring A.1.1 i t ∧ O.1.2 (slotAt O.1.1 i t) = A.1.2 (slotAt A.1.1 i t) ∧
      O.2 (slotAt O.1.1 i t) = A.2 (slotAt A.1.1 i t)
  extra : ∀ i t, t ∈ Ioc r T → ring A.1.1 i t → ¬ ring O.1.1 i t →
    ancestor u r t A i = 0

end TetrominoDeposition.Cell
