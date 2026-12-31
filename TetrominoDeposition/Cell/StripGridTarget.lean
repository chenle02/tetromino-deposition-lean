/-
Le Chen. Allowances and travel on the grid grouped by parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathTarget
public import TetrominoDeposition.Cell.StripTravelTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- The pointwise input to StripHits. The visit set may be restricted
to retained strips. The width w in the range estimate is unrounded. -/
def StripGrid : Prop :=
  ∀ (N : Counts) (b : Bits) (T s : Time) (p n W : ℕ) (v : ℝ → ℝ)
    (a u ν C A R S w w₀ : ℝ) (l : List ℤ),
    0 < w → w ≤ W → T = ((p*n:ℕ):Time)*s →
    wordValue 0 l ∈ routes N (marks b) 0 T 0 →
    wordPay u l = recordScore T u (N,marks b) →
    partitionControl N (marks b) v a u ν C A R S w w₀ T s (p*n) →
    ∀ E : Fin p → Fin n → Set ℤ,
      (∀ h i, ∀ k ∈ E h i,
        let j := h.val*n+i.val
        ¬ avoids (stripTimes T ((j:Time)*s) (((j+1:ℕ):Time)*s) ν W k) N b true T 0 l) →
      ∃ ℓ : Fin p → Fin n → ℕ, (∑ h, ∑ i, (ℓ h i:ℝ)) ≤ 7*C*A*p*n ∧
        ∀ h, (∀ i, (E h i).Finite ∧ (E h i).ncard ≤ ℓ h i) ∧
          ∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f →
            ∀ x : Fin (j+1) → ℤ, (∀ i, x i ∈ E h (f i)) →
              (∑ i : Fin j, (x i.succ - x i.castSucc).natAbs) ≤ 2 * ∑ i, ℓ h i

end TetrominoDeposition.Cell
