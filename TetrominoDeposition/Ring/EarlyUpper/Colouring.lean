/-
Le Chen. Colouring the ring so that sites of one colour are far apart. Book, Chapter 17.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.EarlyUpper

/-- Sites in the full blocks [0, m⌊L/m⌋) are coloured by their residue mod m;
each remaining site has a colour of its own. At most 2m colours. -/
def colour (L m : ℕ) (hm : 0 < m) (x : ZMod L) [NeZero L] : Fin (2*m) :=
  if h : x.val < m * (L / m) then ⟨x.val % m, by have := Nat.mod_lt x.val hm; omega⟩
  else ⟨m + (x.val - m * (L / m)), by
    have h1 := ZMod.val_lt x
    have h2 := Nat.mod_lt L hm
    have h3 := Nat.div_add_mod L m
    omega⟩

/-- Two distinct sites of one colour are at least m apart in both directions
around the ring. -/
lemma colour_far {L m : ℕ} [NeZero L] (hm : 0 < m) {x y : ZMod L} (hxy : x.val < y.val)
    (hc : colour L m hm x = colour L m hm y) :
    m ≤ y.val - x.val ∧ m ≤ L - (y.val - x.val) := by
  have hy := ZMod.val_lt y
  have h3 := Nat.div_add_mod L m
  have h2 := Nat.mod_lt L hm
  unfold colour at hc
  split_ifs at hc with h1 h4 h4
  · simp only [Fin.mk.injEq] at hc
    have hd : m ∣ y.val - x.val := (Nat.modEq_iff_dvd' hxy.le).mp hc
    obtain ⟨k,hk⟩ := hd
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · omega
      · omega
    have hkq : k + 1 ≤ L / m := by
      by_contra hk'
      push Not at hk'
      have : m * (L / m) ≤ m * k := Nat.mul_le_mul_left m (by omega)
      omega
    constructor
    · calc m = m * 1 := (mul_one m).symm
        _ ≤ m * k := Nat.mul_le_mul_left m hk1
        _ = y.val - x.val := hk.symm
    · have : m * (k + 1) ≤ m * (L / m) := Nat.mul_le_mul_left m hkq
      rw [mul_add, mul_one] at this
      omega
  · simp only [Fin.mk.injEq] at hc
    have := Nat.mod_lt x.val hm
    omega
  · simp only [Fin.mk.injEq] at hc
    have := Nat.mod_lt y.val hm
    omega
  · simp only [Fin.mk.injEq] at hc
    omega

end TetrominoDeposition.Ring.EarlyUpper
