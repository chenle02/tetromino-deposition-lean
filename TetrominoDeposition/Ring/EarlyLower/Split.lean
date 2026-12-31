/-
Le Chen. Partition the ring into short intervals of representatives. Book L:rc-early, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Target
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

/-- Work with unnormalized sums so a shorter last bin, or even an empty
one, is harmless. Width ⌊W⌋+1 gives diameter at most W in every bin. -/
lemma split_ring {L : ℕ} [NeZero L] {W : ℝ} (hW : 0 < W) (hw : W ≤ (L:ℝ)) :
    ∃ (m : ℕ) (I : ℕ → Finset (ZMod L)) (z : ℕ → ℤ),
      (∀ f : ZMod L → ℝ, (∑ j ∈ Finset.range m, ∑ x ∈ I j, f x) = ∑ x, f x) ∧
      (∀ j, ∀ x ∈ I j, |(x.val:ℝ) - z j| ≤ 2*W) ∧
      (L:ℝ)*W/2 ≤ ∑ j ∈ Finset.range m, ((I j).card : ℝ)^2 := by
  let b := ⌊W⌋₊ + 1
  let m := L / b + 1
  let f := fun x : ZMod L => x.val / b
  let I := fun j : ℕ => Finset.univ.filter (fun x : ZMod L => f x = j)
  have hmap : ∀ x ∈ (Finset.univ : Finset (ZMod L)), f x ∈ Finset.range m :=
    fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.val_lt.le))
  have hsum : (∑ j ∈ Finset.range m, (I j).card) = L := by
    simpa only [Finset.card_univ,ZMod.card] using (Finset.card_eq_sum_card_fiberwise hmap).symm
  refine ⟨m,I,fun j => ((b*j:ℕ):ℤ),fun g => Finset.sum_fiberwise_of_maps_to hmap g,?_,?_⟩
  · intro j x hx
    have hj := (Finset.mem_filter.mp hx).2
    subst j
    have ht := Nat.div_add_mod x.val b
    have hr : x.val % b ≤ ⌊W⌋₊ := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    have he : (x.val:ℝ) - (↑((b * f x : ℕ) : ℤ) : ℝ) = (x.val % b : ℕ) := by
      rw [sub_eq_iff_eq_add,Int.cast_natCast,add_comm]
      unfold f
      exact_mod_cast ht.symm
    rw [he,abs_of_nonneg (Nat.cast_nonneg _)]
    exact ((Nat.cast_le.mpr hr).trans (Nat.floor_le hW.le)).trans (by linarith)
  · have hm : (m:ℝ)*W ≤ 2*(L:ℝ) := by
      have hb : W ≤ (b:ℝ) := by
        simpa only [b,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one W).le
      have hq : ((L/b:ℕ):ℝ)*b ≤ L := by exact_mod_cast Nat.div_mul_le_self L b
      unfold m
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (L/b)),hq,hw]
    let a := fun j => ((I j).card : ℝ)
    have ha : (∑ j ∈ Finset.range m, a j) = L := by
      unfold a
      exact_mod_cast hsum
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := a)
    rw [ha,Finset.card_range] at hc
    apply le_of_mul_le_mul_left _ (hW.trans_le hw)
    change (L:ℝ) * _ ≤ (L:ℝ) * ∑ j ∈ Finset.range m, a j ^ 2
    linarith only [mul_le_mul_of_nonneg_right hc hW.le,
      mul_le_mul_of_nonneg_right hm
        (show 0 ≤ ∑ j ∈ Finset.range m, a j ^ 2 from
          Finset.sum_nonneg fun _ _ => sq_nonneg _)]

end TetrominoDeposition.Ring.Early
