/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ExtraGainTarget
public import TetrominoDeposition.Cell.FirstSharedClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {w v : List Launch}

/-- Transfer a maximizing decision at j to the position shifted by c. -/
lemma walk_both (Z W : Board) (i i' j c : ℤ) (e : Bool) (h : Profile ℝ)
    (hs : j = i → i' = i+c) :
    ∃ t, paid Z (readRow (i,e) h) j ≤ paid (spread Z i e) h t ∧
      W (j+c) + (readRow (i,e) h j : Value) ≤ spread W i' e (t+c) + (h t : Value) := by
  by_cases hi : j = i
  swap
  · refine ⟨j,?_,?_⟩
    · simp only [paid,readRow,ite_eq_right hi]
      exact add_le_add (spread_floor _ _ _ _) le_rfl
    · simp only [readRow,ite_eq_right hi]
      exact add_le_add (spread_floor _ _ _ _) le_rfl
  subst j
  rw [hs rfl]
  have stay (he : readRow (i,e) h i = h i+1) :
      paid Z (readRow (i,e) h) i ≤ paid (spread Z i e) h i ∧
      W (i+c) + (readRow (i,e) h i : Value) ≤ spread W (i+c) e (i+c) + (h i : Value) := by
    rw [paid_self,paid,he,at_launch,add_assoc,add_comm (1:Value),
      WithBot.coe_add,WithBot.coe_one]
    exact ⟨le_rfl,le_rfl⟩
  cases e with
  | false => exact ⟨i,stay (by simp [readRow])⟩
  | true =>
    have step (l : ℤ) (hl : l = i-1 ∨ l = i+1)
        (he : readRow (i,true) h i = h l) :
        paid Z (readRow (i,true) h) i ≤ paid (spread Z i true) h l ∧
        W (i+c) + (readRow (i,true) h i : Value) ≤ spread W (i+c) true (l+c) + (h l : Value) := by
      rw [paid,paid,he]
      exact ⟨add_le_add (from_center Z hl) le_rfl,
        add_le_add (from_center W (by omega)) le_rfl⟩
    have ht : readRow (i,true) h i = max (h i+1) (max (h (i-1)) (h (i+1))) := by
      simp [readRow]
    rcases max_choice (h i+1) (max (h (i-1)) (h (i+1))) with he|he
    · exact ⟨i,stay (ht.trans he)⟩
    rcases max_choice (h (i-1)) (h (i+1)) with hl|hl
    · exact ⟨i-1,step _ (Or.inl rfl) (ht.trans (he.trans hl))⟩
    · exact ⟨i+1,step _ (Or.inr rfl) (ht.trans (he.trans hl))⟩

end Competition

end TetrominoDeposition.Cell
