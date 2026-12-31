/-
Le Chen. Allowances and travel on the grid grouped by parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripGridTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripGrid

variable {n p : ℕ}

lemma index_lt (h : Fin p) (i : Fin n) : h.val*n+i.val < p*n := by
  have h₁ := Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr h.isLt)
  rw [Nat.succ_mul] at h₁
  exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h₁

lemma blocks (p n : ℕ) (w : ℕ → ℝ) :
    (∑ h : Fin p, ∑ i : Fin n, w (h.val*n+i.val)) = ∑ i ∈ Finset.range (p*n), w i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc, Nat.succ_mul, Finset.sum_range_add]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    exact congrArg (_ + ·) (Fin.sum_univ_eq_sum_range (fun i => w (p*n+i)) n)

end StripGrid

end TetrominoDeposition.Cell
