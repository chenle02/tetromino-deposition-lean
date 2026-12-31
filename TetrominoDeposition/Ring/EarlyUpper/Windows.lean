/-
Le Chen. Windows around sites of one colour project to disjoint sets of sites. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Restriction.Reader

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.EarlyUpper

open Graphical Lift Confined Restriction

/-- The window of radius r around the site x, as lifts. -/
def window {L : ℕ} (x : ZMod L) (r : ℝ) : Set ℤ :=
  Icc ⌈((x.val:ℤ):ℝ) - r⌉ ⌊((x.val:ℤ):ℝ) + r⌋

/-- Sites at least m apart in both directions, with 2r < m, have windows of
radius r that project to disjoint sets of sites. -/
lemma windows_disjoint {L : ℕ} [NeZero L] {x y : ZMod L} {m : ℕ} {r : ℝ}
    (hxy : x.val < y.val) (h1 : m ≤ y.val - x.val) (h2 : m ≤ L - (y.val - x.val))
    (hr : 2*r < m) :
    Disjoint (rep L '' window x r) (rep L '' window y r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁,hz₁,rfl⟩ ⟨z₂,hz₂,he⟩
  rw [window, mem_window] at hz₁ hz₂
  push_cast at hz₁ hz₂
  have hzz : ((z₂ : ℤ) : ZMod L) = ((z₁ : ℤ) : ZMod L) := ZMod.val_injective L (by
    unfold rep at he
    exact_mod_cast he)
  have hd : (L:ℤ) ∣ z₂ - z₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub z₁ z₂ L).mp hzz.symm
  have hyL := ZMod.val_lt y
  have c1 : ((y.val - x.val : ℕ) : ℝ) = (y.val:ℝ) - x.val := by
    rw [Nat.cast_sub hxy.le]
  have c2 : ((L - (y.val - x.val) : ℕ) : ℝ) = (L:ℝ) - ((y.val:ℝ) - x.val) := by
    rw [Nat.cast_sub (by omega), c1]
  have r1 : (m:ℝ) ≤ (y.val:ℝ) - x.val := by rw [← c1]; exact_mod_cast h1
  have r2 : (m:ℝ) ≤ (L:ℝ) - ((y.val:ℝ) - x.val) := by rw [← c2]; exact_mod_cast h2
  have a1 := abs_le.mp hz₁
  have a2 := abs_le.mp hz₂
  have lo : (0:ℝ) < (z₂:ℝ) - z₁ := by linarith [a1.2, a2.1]
  have hi : (z₂:ℝ) - z₁ < L := by linarith [a1.1, a2.2]
  have lo' : 0 < z₂ - z₁ := by exact_mod_cast lo
  have hi' : |z₂ - z₁| < (L:ℤ) := by
    rw [abs_of_pos lo']
    exact_mod_cast hi
  have := Int.eq_zero_of_abs_lt_dvd hd hi'
  omega

end TetrominoDeposition.Ring.EarlyUpper
