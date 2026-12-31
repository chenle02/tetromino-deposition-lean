/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.VacancyRemote

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma vacancy_quiet (Z : Board) (h : e = true → i ≠ k ∧ i ≠ k+1) :
    spread (insertValue Z k ⊥) (imageSite k i) e =
      insertValue (spread Z i e) (nextCut Z k i e) (residual Z k i e) := by
  have hc : nextCut Z k i e = k := by
    unfold nextCut
    split_ifs <;> grind
  have hr : residual Z k i e = ⊥ := by
    rw [residual, ite_eq_right]
    grind
  rw [hc,hr]
  funext j
  obtain ⟨u,rfl⟩ := (assign_bij k).surjective j
  cases u with
  | none =>
    change spread _ _ _ (k+1) = insertValue _ _ _ (k+1)
    rw [at_other _ (image_ne k i).symm,insert_mid,insert_mid]
    intro he
    obtain ⟨h₁,h₂⟩ := h he
    unfold imageSite
    split <;> omega
  | some z =>
    change spread _ _ _ (imageSite k z) = insertValue _ _ _ (imageSite k z)
    rw [insert_image]
    cases e with
    | false => simp only [spread, insert_image, (image_inj k).eq_iff, Bool.false_eq_true,
        false_and, ite_false]
    | true =>
      obtain ⟨h₁,h₂⟩ := h rfl
      exact spread_image Z true (by omega) (by omega)

end Competition

end TetrominoDeposition.Cell
