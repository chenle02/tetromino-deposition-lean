/-
Le Chen. Variation of a sequence with no strict peak between any two sites. Book, Chapter 14.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace TetrominoDeposition.Ages

variable {N : ℕ} {f : ℕ → ℝ}

lemma valley_min (hp : ∀ i j k : ℕ, i < j → j < k → k ≤ N → f j ≤ max (f i) (f k)) :
    ∃ m ≤ N, f m ≤ f N ∧ (∑ j ∈ Finset.range N, |f (j+1)-f j|) = f 0+f N-2*f m := by
  induction N with
  | zero => exact ⟨0,le_rfl,le_rfl,by simp; ring⟩
  | succ n ih =>
    obtain ⟨m,hm,hm',he⟩ := ih fun i j k hi hj hk => hp i j k hi hj (hk.trans (Nat.le_succ _))
    rw [Finset.sum_range_succ,he]
    rcases le_or_gt (f n) (f (n+1)) with h|h
    · exact ⟨m,hm.trans (Nat.le_succ _),hm'.trans h,
        by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring⟩
    have hx : f n ≤ f m := by
      rcases hm.eq_or_lt with h'|h'
      · rw [h']
      exact (le_max_iff.mp (hp m n (n+1) h' (Nat.lt_succ_self _) le_rfl)).resolve_right h.not_ge
    exact ⟨n+1,le_rfl,le_rfl,by rw [abs_of_nonpos (sub_nonpos.mpr h.le)]; linarith only [hx,hm']⟩

end TetrominoDeposition.Ages
