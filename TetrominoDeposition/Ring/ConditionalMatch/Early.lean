/-
Le Chen. The matched spatial scale and the early return window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalMatch.Target

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Matching

/-- The spatial threshold applies up to and including T. -/
lemma early_window {B : ℝ → ℝ} {t₀ T : ℝ} {L : ℕ} (hm : MonotoneOn B (Ici t₀))
    (hp : ∀ s, t₀ ≤ s → 0 < B s) (hT : t₀ ≤ T) (hb : B T = Real.sqrt (L:ℝ)) :
    (B T)^2 = (L:ℝ) ∧ ∀ s : ℝ, t₀ ≤ s → s ≤ T → B s ≤ B T ∧ (B s)^2 ≤ (L:ℝ) := by
  have hw : (B T)^2 = (L:ℝ) := by rw [hb, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨hw,?_⟩
  intro s hs hst
  have h := hm hs hT hst
  exact ⟨h,(pow_le_pow_left₀ (hp s hs).le h 2).trans_eq hw⟩

end TetrominoDeposition.Ring.Matching
