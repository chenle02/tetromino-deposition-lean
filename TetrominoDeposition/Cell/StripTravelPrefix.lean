/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTravelTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripTravel

variable {n : ℕ}

/-- Allowance spent by the time of a given cut. -/
def spent (m : Fin n → ℕ) (k : Fin (n+1)) : ℕ :=
  ∑ i, if i.val < k.val then m i else 0

lemma step (m : Fin n → ℕ) (i : Fin n) :
    spent m i.succ = spent m i.castSucc + m i := by
  have h (k : Fin n) :
      (if k.val < i.succ.val then m k else 0) =
        (if k.val < i.castSucc.val then m k else 0) + (if k = i then m i else 0) := by
    by_cases hk : k = i
    · subst k
      simp
    · have he : k.val < i.succ.val ↔ k.val < i.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [he,ite_eq_right hk,add_zero]
  unfold spent
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

lemma spent_le (m : Fin n → ℕ) (k : Fin (n+1)) : spent m k ≤ ∑ i, m i := by
  exact Finset.sum_le_sum fun i _ => by split <;> simp

/-- Both possible directions across any number of intervening pieces. -/
lemma across {m : Fin n → ℕ} {a : Fin (n+1) → ℤ}
    (h : ∀ i : Fin n, (a i.succ - a i.castSucc).natAbs ≤ m i)
    {i j : Fin (n+1)} (hij : i ≤ j) :
    spent m i + (a j - a i).natAbs ≤ spent m j := by
  have h₁ : Monotone (fun k => (spent m k:ℤ) + a k) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    have := h k
    rw [step]
    omega
  have h₂ : Monotone (fun k => (spent m k:ℤ) - a k) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    have := h k
    rw [step]
    omega
  have hp := h₁ hij
  have hm := h₂ hij
  dsimp only at hp hm
  omega

end StripTravel

end TetrominoDeposition.Cell
