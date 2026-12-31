/-
Le Chen. Splicing mark sequences at their own arrival counts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Cell (tally tally_step)

abbrev MarkWord := ℕ → Bool

/-- Replace i leading marks by the first j marks of the other stream. -/
def patchWord (x y : MarkWord) (i j : ℕ) : MarkWord :=
  fun k => if k < j then y k else x (i + (k-j))

lemma tally_prefix {x y : MarkWord} (e : Bool) (n : ℕ) (h : ∀ k < n, x k = y k) :
    tally e x n = tally e y n := by
  induction n with
  | zero => simp [tally,Cell.pick,Cell.splitCount,Cell.hits]
  | succ n ih =>
    rw [tally_step,tally_step,ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),h n n.lt_succ_self]

lemma tally_tail {x y : MarkWord} (e : Bool) (i j : ℕ) (h : ∀ k, x (i+k) = y (j+k))
    (n : ℕ) :
    tally e x (i+n) + tally e y j = tally e x i + tally e y (j+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc j,tally_step,tally_step,h n]
    omega

lemma patchWord_head (e : Bool) (x y : MarkWord) (i j n : ℕ) (h : n ≤ j) :
    tally e (patchWord x y i j) n = tally e y n :=
  tally_prefix e n fun _ hk => ite_eq_left (hk.trans_le h)

lemma patchWord_tail (e : Bool) (x y : MarkWord) (i j n : ℕ) (h : i ≤ n) :
    tally e (patchWord x y i j) (j+(n-i)) + tally e x i =
      tally e y j + tally e x n := by
  have hh : ∀ k, patchWord x y i j (j+k) = x (i+k) := by
    intro k
    rw [patchWord,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
  rw [tally_tail e j i hh,patchWord_head _ _ _ _ _ j le_rfl,Nat.add_sub_of_le h]

/-- The inserted mark occupies slot j of the new sequence. -/
def addMark (x : MarkWord) (j : ℕ) (a : Bool) : MarkWord :=
  fun k => if k < j then x k else if k = j then a else x (k-1)

lemma addMark_head (e : Bool) (x : MarkWord) (j n : ℕ) (a : Bool) (h : n ≤ j) :
    tally e (addMark x j a) n = tally e x n :=
  tally_prefix e n fun _ hk => ite_eq_left (hk.trans_le h)

lemma addMark_tail (e : Bool) (x : MarkWord) (j n : ℕ) (a : Bool) (h : j ≤ n) :
    tally e (addMark x j a) (n+1) = tally e x n + if a = e then 1 else 0 := by
  have hh : ∀ k, addMark x j a (j+1+k) = x (j+k) := by
    intro k
    rw [addMark,ite_eq_right (by omega),ite_eq_right (by omega),show j+1+k-1 = j+k by omega]
  have ht := tally_tail e (j+1) j hh (n-j)
  rw [show j+1+(n-j) = n+1 by omega, Nat.add_sub_of_le h, tally_step _ _ j,
    addMark_head _ _ _ _ _ le_rfl,show addMark x j a j = a by simp [addMark]] at ht
  omega

end TetrominoDeposition.Shells.Selected
