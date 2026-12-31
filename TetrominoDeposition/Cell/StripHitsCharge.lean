/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsParent

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

lemma allowance {A B X : ℝ} (ha : 1 ≤ A) (hb : 0 ≤ B)
    (h : A^100 * X ≤ A * B) : X ≤ B * A^(-(65:ℝ)) := by
  have hA : 0 < A := by linarith
  have hp : A^100 * A^(-(65:ℝ)) = A^(35:ℝ) := by
    rw [← Real.rpow_natCast A 100, ← Real.rpow_add hA]
    norm_num
  have h₁ : A ≤ A^(35:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le ha (show (1:ℝ) ≤ 35 by norm_num)
  apply le_of_mul_le_mul_left _ (pow_pos hA 100)
  rw [mul_left_comm, hp, mul_comm B]
  exact h.trans (mul_le_mul_of_nonneg_right h₁ hb)

variable {Ω : Type*} {n p : ℕ} {A C : ℝ}

lemma charge (U : Set Ω) (F : Fin p → Set Ω) (K : ℕ)
    {E : Fin p → Fin n → ℤ → Set Ω} (M : Fin p → Fin n → ℤ → Set Ω)
    (hA : 1 ≤ A) (hC : 1 ≤ C) {ω : Ω} {ℓ : Fin p → Fin n → ℕ}
    (ht : (∑ a, ∑ i, (ℓ a i:ℝ)) ≤ C*A*p*n)
    (hf : ∀ a, fits (E a) ω (2 * ∑ i, ℓ a i)) :
    let L := ⌊2*(n:ℝ)*A^100⌋₊
    (∑ a, hits U (F a) K (E a) (M a) ω) ≤
      C*p*n*A^(-(65:ℝ)) + ∑ a, flagged (F a) (M a) K L ω := by
  intro L
  apply sub_le_iff_le_add.mp
  have hc : 0 ≤ C := by linarith
  apply allowance hA (by positivity)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun a _ => parent U (F a) K (M a) hA (hf a))).trans ?_
  exact ht.trans (by ring_nf; exact le_rfl)

end StripHits

end TetrominoDeposition.Cell
