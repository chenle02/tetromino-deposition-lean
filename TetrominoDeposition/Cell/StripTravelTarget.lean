/-
Le Chen. Strip counts and travel along a chain of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

namespace Chord

/-- W is the integer strip width. -/
def stripAllowance (W : ℕ) (d : ℝ) : ℕ := 6 + ⌈d / (W:ℝ)⌉₊

end Chord

open Chord

/-- Z contains the positions of each piece, y the common cut positions,
d bounds the diameters and E records visited strips. The unrounded width
w enters only the comparison with the partition range estimate. -/
def StripTravel : Prop :=
  ∀ (n W : ℕ) (w : ℝ), 0 < w → w ≤ W →
    ∀ (Z : Fin n → Set ℝ) (y : Fin (n+1) → ℝ) (d : Fin n → ℝ) (E : Fin n → Set ℤ),
      (∀ i, 0 ≤ d i ∧ y i.castSucc ∈ Z i ∧ y i.succ ∈ Z i ∧
        (∀ p ∈ Z i, ∀ q ∈ Z i, |p-q| ≤ d i) ∧
        (∀ k ∈ E i, ∃ p ∈ Z i, p ∈ Ico ((k:ℝ)*W) (((k:ℝ)+1)*W))) →
      let ℓ := fun i => stripAllowance W (d i)
      (∀ i, (E i).Finite ∧ (E i).ncard ≤ ℓ i) ∧
      ((∑ i, ℓ i):ℝ) ≤ 7 * ∑ i, (1+d i/w) ∧
      ∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f →
        ∀ x : Fin (j+1) → ℤ, (∀ i, x i ∈ E (f i)) →
          (∑ i : Fin j, (x i.succ - x i.castSucc).natAbs) ≤ 2 * ∑ i, ℓ i

end TetrominoDeposition.Cell
