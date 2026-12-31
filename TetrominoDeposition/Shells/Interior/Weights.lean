/-
Le Chen. The product of the two covers and its total mass. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandLabels

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

def weights (L R : Label) (i : Fin L.1 × Fin R.1) : ℝ := L.wt i.1 * R.wt i.2

variable {L R : Label} {a b c d : ℝ} {J : Set ℤ} {k : ℕ}

lemma weights_nonneg (hl : L.Fits a b J k) (hr : R.Fits c d J k)
    (i : Fin L.1 × Fin R.1) : 0 ≤ weights L R i :=
  mul_nonneg (hl.1 i.1).2.2 (hr.1 i.2).2.2

lemma weights_total (hk : 0 < k) (hl : L.Fits a b J k) (hr : R.Fits c d J k) :
    (∑ i, weights L R i) < (k:ℝ)*k := by
  rw [Fintype.sum_prod_type]
  simp only [weights,← Finset.mul_sum,← Finset.sum_mul]
  have hu : 0 ≤ ∑ i, R.wt i := Finset.sum_nonneg fun i _ => (hr.1 i).2.2
  exact (mul_le_mul_of_nonneg_right hl.2.le hu).trans_lt
    (mul_lt_mul_of_pos_left hr.2 (Nat.cast_pos.mpr hk))

end TetrominoDeposition.Shells.Interior
