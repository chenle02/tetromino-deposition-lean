/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTravelPrefix

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripTravel

variable {n j : ℕ}

/-- Using both endpoints charges a selected piece at most twice. -/
def charge (m : Fin n → ℕ) (i : Fin n) :=
  spent m i.castSucc + spent m i.succ

lemma pair {m : Fin n → ℕ} {a : Fin (n+1) → ℤ}
    (h : ∀ i : Fin n, (a i.succ - a i.castSucc).natAbs ≤ m i)
    {i k : Fin n} (hik : i < k) {x y : ℤ}
    (hx : (x - a i.succ).natAbs ≤ m i)
    (hy : (y - a k.castSucc).natAbs ≤ m k) :
    charge m i + (y-x).natAbs ≤ charge m k := by
  have hgap := across h (show i.succ ≤ k.castSucc by exact hik)
  have hs := step m i
  have ht := step m k
  unfold charge
  omega

lemma telescope {s : Fin (j+1) → ℕ} {D : Fin j → ℕ}
    (h : ∀ i : Fin j, s i.castSucc + D i ≤ s i.succ) :
    ∑ i, D i ≤ s (Fin.last j) := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib] at hb
  have he := (Fin.sum_univ_succ s).symm.trans (Fin.sum_univ_castSucc s)
  omega

lemma travel {m : Fin n → ℕ} {a : Fin (n+1) → ℤ}
    (h : ∀ i : Fin n, (a i.succ - a i.castSucc).natAbs ≤ m i)
    {f : Fin (j+1) → Fin n} (hf : StrictMono f) {x : Fin (j+1) → ℤ}
    (hx : ∀ i, (x i - a (f i).castSucc).natAbs ≤ m (f i) ∧
      (x i - a (f i).succ).natAbs ≤ m (f i)) :
    (∑ i : Fin j, (x i.succ - x i.castSucc).natAbs) ≤ 2 * ∑ i, m i := by
  refine le_trans (telescope (s := fun i => charge m (f i)) ?_) ?_
  · intro i
    exact pair h (hf Fin.castSucc_lt_succ) (hx _).2 (hx _).1
  · rw [two_mul]
    exact Nat.add_le_add (spent_le _ _) (spent_le _ _)

end StripTravel

end TetrominoDeposition.Cell
