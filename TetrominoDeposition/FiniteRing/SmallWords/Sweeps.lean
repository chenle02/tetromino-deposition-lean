/-
Le Chen. The two descending sweeps of the fast word in L:small-words. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.SmallWordsTarget
public import TetrominoDeposition.Ring.FirstSweep

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Small

open Graphical TetrominoDeposition.Ring

private lemma sweep_marks {L : ℕ} (i : Mark) (a : ZMod L) (n : ℕ) :
    (sweep i a n).map Prod.snd = List.replicate n i := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [sweep, List.map_append, List.map_singleton, ih, List.replicate_succ']

/-- Each launch keeps the height already there and passes the right neighbour's
height to the left. Thus the input at offset k reaches every offset j ≤ k. -/
lemma down {L : ℕ} {i : Mark} (hi : Cell.interacting i)
    (hw : Landing.width i < L) (f : Surface L) (a : ZMod L) (n j k : ℕ)
    (hj : j ≤ k) (hk : k ≤ n) :
    f (a + k) ≤ run (sweep i a n) f (a + j) := by
  induction n generalizing a j k with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ n ih =>
    cases k with
    | zero =>
      obtain rfl : j = 0 := by omega
      exact run_grows (sweep_fits hw a (n+1)) f _
    | succ k =>
      have step (r : ℕ) : a + (r.succ : ZMod L) = a + 1 + (r : ZMod L) := by
        rw [Nat.cast_succ, add_comm (r : ZMod L) 1, add_assoc]
      rw [step k, sweep_tail]
      cases j with
      | zero =>
        rw [Nat.cast_zero, add_zero]
        have h := ih (a+1) 0 k (Nat.zero_le k) (Nat.le_of_succ_le_succ hk)
        rw [Nat.cast_zero, add_zero] at h
        exact h.trans (anchor_nondec hi hw a _)
      | succ j =>
        rw [step j]
        exact (ih (a+1) j k (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hk)).trans
          (launch_grows (a := (a,i)) hw _ _)

lemma collect {L : ℕ} [NeZero L] {i : Mark} (hi : Cell.interacting i)
    (hw : Landing.width i < L) :
    ∃ v : List (Letter L), v.map Prod.snd = List.replicate (L-1) i ∧
      ∀ f : Surface L, peak f ≤ run v f 0 := by
  refine ⟨sweep i 0 (L-1), sweep_marks _ _ _, fun f => ?_⟩
  obtain ⟨x,hx⟩ := peak_attained f
  rw [hx]
  have h := down hi hw f 0 (L-1) 0 x.val (Nat.zero_le _) (by have := x.val_lt; omega)
  simpa only [Nat.cast_zero, zero_add, ZMod.natCast_zmod_val] using h

lemma distribute {L : ℕ} [NeZero L] {i : Mark} (hi : Cell.interacting i)
    (hw : Landing.width i < L) (z : ZMod L) :
    ∃ v : List (Letter L), v.map Prod.snd = List.replicate (L-1) i ∧
      ∀ (f : Surface L) (x : ZMod L), f z ≤ run v f x := by
  let a := z - ((L-1 : ℕ) : ZMod L)
  refine ⟨sweep i a (L-1), sweep_marks _ _ _, fun f x => ?_⟩
  have h := down hi hw f a (L-1) (x-a).val (L-1) (by have := (x-a).val_lt; omega) le_rfl
  have hz : a + ((L-1 : ℕ) : ZMod L) = z := sub_add_cancel _ _
  rwa [hz, ZMod.natCast_zmod_val, add_comm a (x-a), sub_add_cancel] at h

end TetrominoDeposition.FiniteRing.Small
