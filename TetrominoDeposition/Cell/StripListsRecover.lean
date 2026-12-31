/-
Le Chen. Counting marked lists with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsPosition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripLists

variable {j L : ℕ} {x y : Fin (j+1) → ℤ}

lemma position_strict (x : Fin (j+1) → ℤ) : StrictMono (position x) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [advance]
  omega

lemma position_lt (hl : (∑ i : Fin j, (jump x i).natAbs) ≤ L) (k : Fin (j+1)) :
    position x k < 2*L+(j+1) := by
  have h : (∑ i : Fin j, if i.val < k.val then label (jump x i) else 0) ≤
      2 * ∑ i : Fin j, (jump x i).natAbs := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact label_le _
    · exact Nat.zero_le _
  unfold position
  omega

lemma recover (h₀ : x 0 = y 0) (hp : position x = position y) : x = y := by
  funext k
  induction k using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    have h := congrFun hp i.succ
    rw [advance,advance,hp] at h
    have he := label_injective (Nat.add_left_cancel h)
    unfold jump at he
    exact sub_left_inj.mp (ih ▸ he : x i.succ - y i.castSucc = y i.succ - y i.castSucc)

end StripLists

end TetrominoDeposition.Cell
