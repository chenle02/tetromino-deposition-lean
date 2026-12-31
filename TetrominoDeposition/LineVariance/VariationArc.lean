/-
L:slope-ages. The arc from the left exterior site through the footprint to the right
exterior site. Book, Chapter 8.
-/
module

public import TetrominoDeposition.LineVariance.VariationTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.Arc

open TetrominoDeposition.Ring

/-- The first n edges of a walk, with vertices numbered from zero. -/
def variation (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, |f (i+1) - f i|

private lemma split_at (f : ℕ → ℝ) {m n : ℕ} (hm : m ≤ n) :
    variation f n = variation f m + variation (fun i => f (m+i)) (n-m) := by
  unfold variation
  simpa only [Nat.add_sub_of_le hm, Nat.add_assoc] using
    Finset.sum_range_add (fun i => |f (i+1) - f i|) m (n-m)

private lemma endpoints (f : ℕ → ℝ) (n : ℕ) :
    |f n - f 0| ≤ variation f n := by
  rw [← Finset.sum_range_sub f n]
  exact Finset.abs_sum_le_sum_abs (fun i => f (i+1) - f i) (Finset.range n)

private lemma through_vertex (f : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    |f i - f 0| + |f n - f i| ≤ variation f n := by
  rw [split_at f hi]
  refine add_le_add (endpoints f i) ?_
  simpa only [Nat.add_sub_of_le hi, Nat.add_zero] using
    endpoints (fun j => f (i+j)) (n-i)

/-- A value bracketed by old vertices need not occur at a vertex.
For an excursion above both ends use the upper witness, and for an
excursion below both ends use the lower witness. -/
private lemma through_value (f : ℕ → ℝ) {n : ℕ} {t : ℝ}
    (lo : ∃ i ≤ n, f i ≤ t) (hi : ∃ i ≤ n, t ≤ f i) :
    |t - f 0| + |f n - t| ≤ variation f n := by
  obtain ⟨i, hi', hlow⟩ := lo
  obtain ⟨j, hj, hupp⟩ := hi
  rcases abs_choice (t - f 0) with p | p <;>
    rcases abs_choice (f n - t) with q | q <;> rw [p, q]
  · linarith only [le_abs_self (f n - f 0), endpoints f n]
  · linarith only [hupp, le_abs_self (f j - f 0), neg_le_abs (f n - f j),
      through_vertex f hj]
  · linarith only [hlow, neg_le_abs (f i - f 0), le_abs_self (f n - f i),
      through_vertex f hi']
  · linarith only [neg_le_abs (f n - f 0), endpoints f n]

private lemma flat_interior (g : ℕ → ℝ) {w : ℕ} (hw : 0 < w) {t : ℝ}
    (mid : ∀ i, 0 < i → i ≤ w → g i = t) :
    variation g (w+1) = |t - g 0| + |g (w+1) - t| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  unfold variation
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have zero : (∑ i ∈ Finset.range m, |g (i+1+1) - g (i+1)|) = 0 := by
    refine Finset.sum_eq_zero fun i h => ?_
    have := Finset.mem_range.mp h
    rw [mid _ (by omega) (by omega), mid _ (by omega) (by omega), sub_self, abs_zero]
  rw [zero, zero_add, mid 1 (by omega) (by omega), mid (m+1) (by omega) le_rfl]

variable {L : ℕ} [NeZero L]

/-- Start one step before the anchor. Only indices below L label edges,
but index L is also used as the endpoint of the final edge. -/
def site (a : ZMod L) (i : ℕ) : ZMod L := a - 1 + i

private lemma one_turn (a : ZMod L) (h : Surface L) :
    cyclicVar h = variation (fun i => h (site a i)) L := by
  symm
  refine Finset.sum_bij (fun i _ => site a i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj eq
    have e := congrArg ZMod.val (add_left_cancel (show a - 1 + (i : ZMod L) =
      a - 1 + (j : ZMod L) from eq))
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at e
  · intro b _
    refine ⟨(b - (a - 1)).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [site, ZMod.natCast_zmod_val, add_sub_cancel]
  · intro i _
    simp only [site, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Flattening the interior of the arc cannot increase cyclic variation.
For w + 1 = L, the comparison after the cut is an empty sum. -/
lemma contract (a : ZMod L) {w : ℕ} (hw : 0 < w) (fit : w < L)
    (f g : Surface L) (t : ℝ)
    (mid : ∀ i, 0 < i → i ≤ w → g (site a i) = t)
    (out : ∀ i ≤ L, i = 0 ∨ w < i → g (site a i) = f (site a i))
    (lo : ∃ i ≤ w+1, f (site a i) ≤ t) (hi : ∃ i ≤ w+1, t ≤ f (site a i)) :
    cyclicVar g ≤ cyclicVar f := by
  have cut : w+1 ≤ L := fit
  rw [one_turn a g, one_turn a f, split_at _ cut, split_at (fun i => f (site a i)) cut]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [flat_interior _ hw mid, out 0 (Nat.zero_le L) (.inl rfl),
      out (w+1) cut (.inr (Nat.lt_succ_self _))]
    exact through_value (fun i => f (site a i)) lo hi
  · refine Finset.sum_congr rfl fun i hi' => ?_
    have := Finset.mem_range.mp hi'
    dsimp only
    rw [out (w+1+(i+1)) (by omega) (.inr (by omega)),
      out (w+1+i) (by omega) (.inr (by omega))]

end TetrominoDeposition.LineVariance.Arc
