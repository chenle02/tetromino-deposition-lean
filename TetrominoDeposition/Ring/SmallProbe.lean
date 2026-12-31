/-
Le Chen. Test the last launch against the difference of two adjacent columns. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.GainBounds
import Mathlib.Tactic.SplitIfs

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

variable {L : ℕ}

def smallProbe (a x : ZMod L) : ℝ :=
  (if x = a then 1 else 0) - (if x = a-1 then 1 else 0)

/-- The column just before the anchor may be read for contact, but it is
outside the footprint. A hit there would force j+1 to vanish modulo L. -/
lemma launch_before_anchor {a : Letter L} (ha : Landing.width a.2 < L) (hL : 3 ≤ L)
    (f : Surface L) : launch f a (a.1-1) = f (a.1-1) := by
  apply off_foot
  intro j hj he
  obtain ⟨hj₀, hjw⟩ := Landing.footprint_width hj
  have ht : a.1 + ((j+1 : ℤ) : ZMod L) = a.1 + ((0 : ℤ) : ZMod L) := by
    rw [Int.cast_add, Int.cast_one, ← add_assoc, he, sub_add_cancel, Int.cast_zero, add_zero]
  have hz := Landing.offset_cast_inj (L := L) (i := j+1) (j := 0)
    (by omega) le_rfl (by omega) ((show (0 : ℤ).toNat < 3 by decide).trans_le hL)
    (add_left_cancel ht)
  omega

variable [NeZero L]

lemma sum_mul_small (a : ZMod L) (d : Surface L) :
    (∑ x, d x * smallProbe a x) = d a - d (a-1) := by
  simp only [smallProbe, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq']

lemma sum_small_x (a : ZMod L) : (∑ x, smallProbe a x) = 0 := by
  simpa only [one_mul, sub_self] using sum_mul_small a (fun _ => 1)

lemma sum_small_a (x : ZMod L) : (∑ a, smallProbe a x) = 0 := by
  simp only [smallProbe, eq_sub_iff_add_eq, Finset.sum_sub_distrib]
  rw [Fintype.sum_ite_eq x (fun _ => (1 : ℝ)),
    Fintype.sum_ite_eq (x+1) (fun _ => (1 : ℝ)), sub_self]

lemma sum_small_sq (a : ZMod L) : (∑ x, smallProbe a x ^ 2) ≤ 2 := by
  simp_rw [sq]
  rw [sum_mul_small a (smallProbe a)]
  unfold smallProbe
  split_ifs <;> norm_num

lemma smallProbe_gain {a : Letter L} (ha : Landing.width a.2 < L) (hL : 3 ≤ L)
    (f : Surface L) :
    1 ≤ ∑ x, (launch f a x - f x) * smallProbe a.1 x := by
  rw [sum_mul_small a.1 (fun x => launch f a x - f x),
    launch_before_anchor (a := a) ha hL f, sub_self, sub_zero]
  exact le_sub_iff_add_le'.mpr (anchor_gain ha f)

end TetrominoDeposition.Ring
