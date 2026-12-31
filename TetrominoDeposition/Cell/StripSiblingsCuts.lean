/-
Le Chen. Nonoverlap of different children. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsTarget
public import TetrominoDeposition.Cell.SeparatedPieces
public import TetrominoDeposition.Cell.StripVisitsIndex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {n : ℕ} {i k : Fin n} {t s l a b : Time}

lemma apart (hne : i ≠ k) (t l : Time) :
    t + (i.val:Time)*l + l ≤ t + (k.val:Time)*l ∨
    t + (k.val:Time)*l + l ≤ t + (i.val:Time)*l := by
  have step {j m : Fin n} (h : j < m) :
      t + (j.val:Time)*l + l ≤ t + (m.val:Time)*l := by
    rw [add_assoc]
    exact add_le_add_right (StripVisits.endpoint (⟨j.val,h⟩ : Fin m.val) l) _
  exact (lt_or_gt_of_ne hne).imp step step

lemma commute (h : a+l ≤ b ∨ b+l ≤ a) (v u : SlideList) (f g p : Film) :
    refreshChild a l v (refreshChild b l u f p) g =
      refreshChild b l u (refreshChild a l v f g) p := by
  unfold refreshChild
  rcases h with h|h
  · exact (refresh_commute h _ _ _ _).symm
  · exact refresh_commute h _ _ _ _

def unchanged (ρ : Measure Film) (X : Film → Film → Film) (D : Film → ℝ) : Prop :=
  ∀ᵐ p ∂ρ.prod ρ, D (X p.1 p.2) = D p.1

end StripSiblings

end TetrominoDeposition.Cell
