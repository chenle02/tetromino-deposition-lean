/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.SearchFinite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {x y z q : ℤ} {J C : Finset ℤ} {s t u r : Time} {m k : ℕ}

lemma series_drop {w : Set Time} (h : series n s J C (k+1) x w) :
    series n s J C k x w := by
  induction k generalizing w x with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hf,c,hc,tail⟩ := h
    exact ⟨u,hu,j,hj,hf,c,hc,ih tail⟩

lemma ahead_drop (h : ahead n t J C (k+1) x s) : ahead n t J C k x s := by
  induction k generalizing s x with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,c,hc,hf,j,hj,tail⟩ := h
    exact ⟨u,hu,c,hc,hf,j,hj,ih tail⟩

lemma extent_spec {e : ℕ → Prop} (zero : e 0) (drop : ∀ i, e (i+1) → e i)
    (hf : ∃ i, ¬e (i+1)) : e k ↔ k ≤ extent e := by
  classical
  rw [extent,dite_eq_left hf]
  constructor
  · intro hk
    by_contra! hlt
    refine Nat.find_spec hf ?_
    have down : ∀ j ≤ k, e j := by
      intro j hj
      induction hj using Nat.decreasingInduction with
      | self => exact hk
      | of_succ i _ ih => exact drop i ih
    exact down _ hlt
  · intro hk
    cases k with
    | zero => exact zero
    | succ k => exact of_not_not (Nat.find_min hf hk)

def exactDepth (n : Counts) :=
  ∀ side J C s t, s ≤ t → ∀ z k,
    let e := seek side n J C s t z
    e k ↔ k ≤ extent e

theorem exactDepth_of_finite (h : ∀ side J C, boundedSearch n side J C) : exactDepth n := by
  intro side J C s t hst z k
  refine extent_spec ?_ ?_ (h side J C s t hst z)
  · cases side <;> trivial
  · intro i
    cases side
    · exact series_drop
    · exact ahead_drop

end TetrominoDeposition.Cell
