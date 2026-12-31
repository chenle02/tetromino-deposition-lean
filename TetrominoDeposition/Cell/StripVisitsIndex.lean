/-
Le Chen. Endpoints and the number of retained triples. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripVisitsTarget
public import TetrominoDeposition.Cell.StripAverageLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripVisits

variable {j n : ℕ} {s l T : Time}

lemma endpoint {d : ℕ} (i : Fin d) (h : Time) :
    (i.val:Time)*h + h ≤ (d:Time)*h := by
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) zero_le

lemma end_le (ht : (j:Time)*s = T) (hs : (n:Time)*l = s) (i : Fin j) (k : Fin n) :
    (i.val:Time)*s + (k.val:Time)*l + l ≤ T := by
  rw [add_assoc]
  have hk := endpoint k l
  rw [hs] at hk
  exact (add_le_add_right hk _).trans ((endpoint i s).trans_eq ht)

lemma triples (j n K : ℕ) :
    let J := (Finset.univ : Finset (Fin j)) ×ˢ ((Finset.univ : Finset (Fin n)) ×ˢ shifts K)
    (J.card:ℝ) = (j:ℝ)*n*(2*(K:ℝ)+1) := by
  intro J
  simp only [J, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul,
    strips_card, mul_assoc]

end StripVisits

end TetrominoDeposition.Cell
