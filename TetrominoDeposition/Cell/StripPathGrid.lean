/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathPosition

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripPath

variable {n : Counts} {b : Bits} {s t r T : Time} {w : Set Time}
  {x y z a d q : ℤ} {l cs : List ℤ}

lemma times {i j : ℕ} (h : i ≤ j) (s : Time) :
    (i:Time)*s ≤ (j:Time)*s :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) bot_le

lemma total_pay (u : ℝ) (X Q : Time → ℤ) (s : Time) (j : ℕ) :
    (∑ i ∈ Finset.range j, piecePay u (X ((i:Time)*s)) (X (((i+1:ℕ):Time)*s))
      (Q ((i:Time)*s) - Q (((i+1:ℕ):Time)*s))) =
    piecePay u (X 0) (X ((j:Time)*s)) (Q 0 - Q ((j:Time)*s)) := by
  induction j with
  | zero => simp [piecePay]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih]
    unfold piecePay
    push_cast
    ring

lemma grid {j : ℕ} {u : ℝ} {X Q : Time → ℤ}
    (ht : T = (j:Time)*s)
    (h : ∀ r ≤ T, upper n b T l r (X r) (Q r))
    (hx : X 0 = 0 + l.sum) (hq : Q 0 = (l.count 0:ℤ)) (hy : X T = 0) (hd : Q T = 0)
    (hp : wordPay u l = recordScore T u (n,marks b)) :
    optimalPieces n (marks b) u T s j (fun i => X ((i:Time)*s))
      (fun i => Q ((i:Time)*s) - Q (((i+1:ℕ):Time)*s)) := by
  refine ⟨by simpa only [ht] using hy, ?_, ?_⟩
  · intro i hi
    have he := (times (Nat.succ_le_iff.mpr hi) s).trans_eq ht.symm
    have hs := times (Nat.le_succ i) s
    exact section_weight hs he (h _ (hs.trans he)) (h _ he)
  · rw [total_pay, ← ht, hx,hq,hy,hd]
    simpa only [piecePay,wordPay,zero_add,sub_zero,Int.cast_zero,Int.cast_natCast,recordScore] using hp

end StripPath

end TetrominoDeposition.Cell
