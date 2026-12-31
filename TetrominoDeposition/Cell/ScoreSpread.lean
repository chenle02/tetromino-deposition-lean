/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ImageLabel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma at_launch (Z : Board) (i : ℤ) (e : Bool) :
    spread Z i e i = Z i + 1 := ite_eq_left rfl

lemma at_neighbor (Z : Board) (h : j = i-1 ∨ j = i+1) :
    spread Z i true j = max (Z j) (Z i) := by
  rw [spread, ite_eq_right (by omega), ite_eq_left ⟨rfl,h⟩]

lemma at_other (Z : Board) (h : j ≠ i)
    (ha : e = true → j ≠ i-1 ∧ j ≠ i+1) :
    spread Z i e j = Z j := by
  rw [spread, ite_eq_right h, ite_eq_right]
  rintro ⟨he,hj⟩
  obtain ⟨hl,hr⟩ := ha he
  exact hj.elim hl hr

lemma spread_floor (Z : Board) (i j : ℤ) (e : Bool) : Z j ≤ spread Z i e j := by
  unfold spread
  split
  · subst j
    simpa using add_le_add (le_refl (Z i)) (zero_le_one' Value)
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma spread_inert (hi : Z i = ⊥) (e : Bool) : spread Z i e = Z := by
  funext j
  by_cases h : j = i
  · subst j
    simp [at_launch,hi]
  · simp [spread,h,hi]

lemma spread_vacant (Z : Board) (k : ℤ) (e : Bool) :
    spread (insertValue Z k ⊥) (k+1) e = insertValue Z k ⊥ :=
  spread_inert (insert_mid _ _ _) e

end Competition

end TetrominoDeposition.Cell
