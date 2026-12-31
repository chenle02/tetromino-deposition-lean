/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.LineValue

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

lemma stable_move (e d : Bool) (f g : Profile ℝ)
    (h : ∀ c ∈ readers (cell e), f c ≤ g c)
    (he : f (bestMove e true d g) = g (bestMove e true d g)) :
    bestMove e true d f = bestMove e true d g := by
  cases e with
  | false => rfl
  | true =>
    have hm := h (-1) (by decide)
    have hz := h 0 (by decide)
    have hp := h 1 (by decide)
    cases d <;> simp only [bestMove,ite_true,Bool.false_eq_true,ite_false,true_and,neg_neg]
      at he ⊢ <;> split_ifs at he ⊢ <;> grind

def priorCompare (u : ℝ) (r t : Time) (O A : ParentHistory) (i : ℤ) : Prop :=
  priorValue u O t i ≤ priorValue u A t i ∧
    (openOrigin u r t O i = 0 ∨ priorValue u O t i < priorValue u A t i →
      openOrigin u r t A i = 0)

def valueCompare (u : ℝ) (r t : Time) (O A : ParentHistory) (i : ℤ) : Prop :=
  lineValue u O t i ≤ lineValue u A t i ∧
    (ancestor u r t O i = 0 ∨ lineValue u O t i < lineValue u A t i →
      ancestor u r t A i = 0)

def rowCompare (u : ℝ) (r t : Time) (O A : ParentHistory) (i : ℤ) : Prop :=
  ∀ c : ℤ, -1 ≤ c → c ≤ 1 → priorCompare u r t O A (i+c)

lemma rowCompare.dom (h : rowCompare u r t O A i) (e : Bool) :
    ∀ c ∈ readers (cell e), priorRow u O t i c ≤ priorRow u A t i c := by
  intro c hc
  rw [(cell_data _).2.1] at hc
  exact (h c (by split at hc <;> simp at hc <;> omega)
    (by split at hc <;> simp at hc <;> omega)).1

lemma rowCompare.inherits (h : rowCompare u r t O A i) (e d : Bool)
    (he : eligible u r t O i e d = true) : eligible u r t A i e d = true := by
  let c := proposedOffset u t A i e d
  have hc : c ∈ readers (cell e) := best_legal _ _ _ _
  have hi := h.dom e c hc
  have hr : priorCompare u r t O A (i+c) := by
    rw [(cell_data _).2.1] at hc
    exact h c (by split at hc <;> simp at hc <;> omega)
      (by split at hc <;> simp at hc <;> omega)
  apply decide_eq_true
  apply hr.2
  rcases hi.eq_or_lt with eq|lt
  · have hs : proposedOffset u t O i e d = c :=
      stable_move e d _ _ (h.dom e) eq
    exact Or.inl (hs ▸ (of_decide_eq_true he : openOrigin u r t O
      (i + proposedOffset u t O i e d) = 0))
  exact Or.inr lt

end TetrominoDeposition.Cell
