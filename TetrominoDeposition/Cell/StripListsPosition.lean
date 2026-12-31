/-
Le Chen. Counting marked lists with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripLists

variable {j : ℕ}

/-- A negative step uses the preceding odd label. -/
def label (d : ℤ) : ℕ := if 0 ≤ d then 2*d.natAbs else 2*d.natAbs-1

lemma label_le (d : ℤ) : label d ≤ 2*d.natAbs := by unfold label; split <;> omega

lemma label_injective : Function.Injective label := by
  intro a b h
  unfold label at h
  split_ifs at h <;> omega

def jump (x : Fin (j+1) → ℤ) (i : Fin j) := x i.succ - x i.castSucc

def position (x : Fin (j+1) → ℤ) (k : Fin (j+1)) : ℕ :=
  k.val + ∑ i : Fin j, if i.val < k.val then label (jump x i) else 0

lemma advance (x : Fin (j+1) → ℤ) (i : Fin j) :
    position x i.succ = position x i.castSucc + 1 + label (jump x i) := by
  have he (k : Fin j) :
      (if k.val < i.succ.val then label (jump x k) else 0) =
        (if k.val < i.castSucc.val then label (jump x k) else 0) +
        (if k = i then label (jump x i) else 0) := by
    by_cases hk : k = i
    · subst k
      simp
    · have hlt : k.val < i.succ.val ↔ k.val < i.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      simp only [hlt,ite_eq_right hk,add_zero]
  unfold position
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
  omega

end StripLists

end TetrominoDeposition.Cell
