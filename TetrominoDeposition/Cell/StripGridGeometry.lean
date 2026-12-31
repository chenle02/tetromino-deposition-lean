/-
Le Chen. Allowances and travel on the grid grouped by parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripGridBlocks
public import TetrominoDeposition.Cell.StripTravelClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripGrid

variable {p n W : ℕ} {w C A : ℝ}

lemma grouped (hw : 0 < w) (hW : w ≤ W)
    (Z : ℕ → Set ℝ) (y d : ℕ → ℝ) (E : Fin p → Fin n → Set ℤ)
    (hs : (∑ j ∈ Finset.range (p*n), (1+d j/w)) ≤ C*A*(p*n:ℕ))
    (hd : ∀ j < p*n, 0 ≤ d j ∧ y j ∈ Z j ∧ y (j+1) ∈ Z j ∧
      ∀ x ∈ Z j, ∀ z ∈ Z j, |x-z| ≤ d j)
    (he : ∀ h i, ∀ k ∈ E h i,
      ∃ x ∈ Z (h.val*n+i.val), x ∈ Ico ((k:ℝ)*W) (((k:ℝ)+1)*W)) :
    ∃ ℓ : Fin p → Fin n → ℕ, (∑ h, ∑ i, (ℓ h i:ℝ)) ≤ 7*C*A*p*n ∧
      ∀ h, (∀ i, (E h i).Finite ∧ (E h i).ncard ≤ ℓ h i) ∧
        ∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f →
          ∀ x : Fin (j+1) → ℤ, (∀ i, x i ∈ E h (f i)) →
            (∑ i : Fin j, (x i.succ - x i.castSucc).natAbs) ≤ 2 * ∑ i, ℓ h i := by
  let atChild := fun (h : Fin p) (i : Fin n) => h.val*n+i.val
  have hb (h : Fin p) := stripTravel n W w hw hW
    (fun i => Z (atChild h i)) (fun i => y (h.val*n+i.val))
    (fun i => d (atChild h i)) (E h) (fun i => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hd _ (index_lt h i)
      exact ⟨h₁,h₂,h₃,h₄,he h i⟩)
  refine ⟨fun h i => stripAllowance W (d (atChild h i)),?_,
    fun h => ⟨(hb h).1,(hb h).2.2⟩⟩
  refine (Finset.sum_le_sum (fun h _ => (hb h).2.1)).trans ?_
  rw [← Finset.mul_sum]
  rw [← blocks p n (fun j => 1+d j/w)] at hs
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 7)).trans_eq
    (by push_cast; ring)

end StripGrid

end TetrominoDeposition.Cell
