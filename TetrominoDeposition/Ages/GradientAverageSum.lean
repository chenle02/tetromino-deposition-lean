/-
Le Chen. Average two translated grids of mean increments by telescoping. Book, Chapter 14.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

/-- The starting offsets are fixed. The pointwise speed bound controls
the two right endpoints, so the remaining error is independent of n. -/
lemma gradient_average_sum {A B p T v : ℝ} (m : ℝ → ℝ)
    (hp : 0 ≤ p) (hT : 0 ≤ T) (hm : ∀ s, 0 ≤ s → m s ≤ s*v)
    (h : ∀ z, 0 ≤ z → A ≤ (2*(m (T+z) - m z - m T) + B) +
      (2*(m (T+(p+z)) - m (p+z) - m T) + B)) :
    A ≤ 4*(T*v-m T) + 2*B := by
  have hs (n : ℕ) : (n:ℝ)*(A + 4*m T - 2*B) ≤
      2*(m (n*T)-m 0) + 2*(m (p+n*T)-m p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hj := h (n*T) (mul_nonneg (Nat.cast_nonneg n) hT)
      rw [Nat.cast_succ, show ((n:ℝ)+1)*T = T+n*T by ring,
        show p+(T+n*T) = T+(p+n*T) by ring]
      linarith only [ih,hj]
  by_contra! he
  let d := A - (4*(T*v-m T) + 2*B)
  have hd : 0 < d := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*p*v - 2*m 0 - 2*m p)/d)
  have h' := (div_lt_iff₀ hd).mp hn
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hT
  unfold d at h'
  linarith only [hs n, hm _ ht, hm _ (add_nonneg hp ht), h']

end TetrominoDeposition.Ages.Diagram
