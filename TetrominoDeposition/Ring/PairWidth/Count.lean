/-
Le Chen. Counting ordered pairs at distance at least one third of the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairWidth.Target
import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.PairWidth

variable {L : ℕ} [NeZero L]

/-- Use the offsets from ⌈L/3⌉ through ⌊2L/3⌋. Each is smaller than L,
so adding them to one fixed site never counts a destination twice. -/
lemma count_from (hL : 6 ≤ L) (x : ZMod L) :
    L ≤ 4 * (Finset.univ.filter fun y => L ≤ 3 * cycleDist x y).card := by
  let I := Finset.Icc ((L + 2) / 3) (2 * L / 3)
  have hi (k : ℕ) (hk : k ∈ I) :
      0 < k ∧ k < L ∧ L ≤ 3 * min k (L - k) := by
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hk
    omega
  have hu : L ≤ 4 * I.card := by
    unfold I
    rw [Nat.card_Icc]
    omega
  refine hu.trans (Nat.mul_le_mul_left _ (Finset.card_le_card_of_injOn
    (fun k : ℕ => x + (k : ZMod L)) ?_ ?_))
  · intro k hk
    obtain ⟨hp, hl, hd⟩ := hi k hk
    have hn : (k : ZMod L) ≠ 0 := by
      intro h
      have he := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hl, ZMod.val_zero] at he
      exact hp.ne' he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change L ≤ 3 * cycleDist x (x + (k : ZMod L))
    rw [cycleDist, add_sub_cancel_left, ← neg_sub (x + (k : ZMod L)) x,
      add_sub_cancel_left, ZMod.neg_val, ite_eq_right hn, ZMod.val_natCast_of_lt hl]
    exact hd
  · intro i hi' j hj' he
    have he' := congrArg ZMod.val (add_left_cancel he : (i : ZMod L) = j)
    rwa [ZMod.val_natCast_of_lt (hi i hi').2.1,
      ZMod.val_natCast_of_lt (hi j hj').2.1] at he'

lemma count (hL : 6 ≤ L) :
    L^2 ≤ 4 * ∑ x : ZMod L,
      (Finset.univ.filter fun y => L ≤ 3 * cycleDist x y).card := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
    count_from hL x
  simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    ← Finset.mul_sum, pow_two] using hs

end TetrominoDeposition.Ring.PairWidth
