/-
Le Chen. Allowances and travel on the grid grouped by parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripGridTarget
public import TetrominoDeposition.Cell.PieceGrid

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripGrid

variable {N : Counts} {b : Bits} {s T : Time} {x k : ℕ → ℤ}
  {j : ℕ} {a u ν C A R S w w₀ : ℝ} {v : ℝ → ℝ}

lemma pieces (h : partitionControl N (marks b) v a u ν C A R S w w₀ T s j)
    (ho : optimalPieces N (marks b) u T s j x k) :
    let Z := gridSet N (marks b) T ν s x k
    let y := gridPoint T ν s x
    ∃ d : ℕ → ℝ, (∑ i ∈ Finset.range j, (1+d i/w)) ≤ C*A*j ∧
      ∀ i < j, 0 ≤ d i ∧ y i ∈ Z i ∧ y (i+1) ∈ Z i ∧
        ∀ z ∈ Z i, ∀ z' ∈ Z i, |z-z'| ≤ d i := by
  intro Z y
  obtain ⟨d,hs,hd⟩ := h _ _ ho
  refine ⟨d,hs,?_⟩
  intro i hi
  have hw := ho.2.1 i hi
  have ht : (i:Time)*s ≤ ((i+1:ℕ):Time)*s := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact le_self_add
  exact ⟨(hd i hi).1,first_mem ht hw T ν,last_mem ht hw T ν,(hd i hi).2.2.1⟩

end StripGrid

end TetrominoDeposition.Cell
