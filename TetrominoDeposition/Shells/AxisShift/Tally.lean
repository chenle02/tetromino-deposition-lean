/-
Le Chen. The bits on the two sides of a fixed cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.AxisShift

open Cell (tally tally_step)

lemma tally_zero (e : Bool) (b : ℕ → Bool) : tally e b 0 = 0 := by
  simp [tally, Cell.pick, Cell.splitCount, Cell.hits]

lemma tally_window (e : Bool) (b : ℕ → Bool) (K r : ℕ) :
    tally e b (K+r) = tally e b K + tally e (fun j => b (K+j)) r := by
  induction r with
  | zero => rw [Nat.add_zero,tally_zero,Nat.add_zero]
  | succ r ih =>
    rw [Nat.add_succ,tally_step e b (K+r),ih,tally_step e _ r,Nat.add_assoc]

/-- Read the K old entries before the cut in reverse, then the other row
in its original order. The bit at index K of the first row is unused. -/
def turned (K : ℕ) (b c : ℕ → Bool) (j : ℕ) : Bool :=
  if j < K then b (K-j-1) else c (j-K)

lemma tally_prefix (e : Bool) (b c : ℕ → Bool) {K r : ℕ} (hr : r ≤ K) :
    tally e (turned K b c) r + tally e b (K-r) = tally e b K := by
  induction r with
  | zero => rw [Nat.sub_zero,tally_zero,Nat.zero_add]
  | succ r ih =>
    have hj : r < K := by omega
    have step := tally_step e b (K-r-1)
    rw [show K-r-1+1 = K-r by omega] at step
    have he := ih hj.le
    rw [tally_step e (turned K b c) r,
      show turned K b c r = b (K-r-1) by simp [turned,hj],
      show K-(r+1) = K-r-1 by omega]
    omega

/-- Of the K entries before the cut, L have yet to be reached in
reverse order. The second row can start only when L is zero. -/
lemma tally_back (e : Bool) (b c : ℕ → Bool) (K L r : ℕ)
    (hl : L ≤ K) (hz : L = 0 ∨ r = 0) :
    tally e (turned K b c) (K-L+r) = tally e b K - tally e b L + tally e c r := by
  rcases hz with h|h
  · subst L
    have hp := tally_prefix e b c (K := K) (r := K) le_rfl
    rw [Nat.sub_self,tally_zero,Nat.add_zero] at hp
    have hc : (fun j => turned K b c (K+j)) = c := by
      funext j
      unfold turned
      rw [ite_eq_right (show ¬ K+j < K by omega),Nat.add_sub_cancel_left]
    rw [Nat.sub_zero,tally_zero,Nat.sub_zero,tally_window,hp,hc]
  · subst r
    have hp := tally_prefix e b c (K := K) (r := K-L) (by omega)
    rw [show K-(K-L) = L by omega] at hp
    rw [Nat.add_zero,tally_zero,Nat.add_zero]
    omega

end TetrominoDeposition.Shells.AxisShift
