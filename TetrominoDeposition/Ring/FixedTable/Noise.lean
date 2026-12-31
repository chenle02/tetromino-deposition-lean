/-
Le Chen. Count error at every sufficiently large matching circumference. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedTable.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.FixedTable

/-- A large circumference forces every matching time beyond the
chosen cutoff, even if the physical scale has plateaus. -/
lemma at_match {B : ℝ → ℝ} {t₀ a R : ℝ} (hr : Box.firstRatios B t₀ a R)
    (noise : ∀ η : ℝ, 0 < η → ∃ s : ℝ, ∀ t : ℝ, s ≤ t → Real.sqrt t / (B t)^2 ≤ η) :
    ∀ η : ℝ, 0 < η → ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∀ T : ℝ,
      t₀ ≤ T → (B T)^2 = (L:ℝ) → Real.sqrt T / L ≤ η := by
  intro η hη
  obtain ⟨s,hs⟩ := noise η hη
  obtain ⟨m,hm⟩ := exists_nat_gt ((B (max t₀ s))^2)
  refine ⟨m,?_⟩
  intro L hl T ht he
  have hh : s ≤ T := by
    by_contra! h
    have hb := hr.2.2.2.2.1 ht (le_max_left t₀ s) (h.le.trans (le_max_right _ _))
    have hw := pow_le_pow_left₀ (hr.2.2.2.1 T ht).le hb 2
    exact hm.not_ge (((Nat.cast_le.mpr hl).trans_eq he.symm).trans hw)
  rw [← he]
  exact hs T hh

end TetrominoDeposition.Ring.FixedTable
