/-
Le Chen. Matching the physical line length to the ring circumference. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Ring

/-- E:rc-match on the large-time domain of the first ratios. Choose
one matching time for each width before specializing the tilt velocity.
The physical inverse identity gives the speed scale and uniqueness. -/
def ConditionalMatch : Prop :=
  ∀ (B : ℝ → ℝ) (t₀ a R : ℝ), Box.firstRatios B t₀ a R →
    ContinuousOn B (Ici t₀) ∧ Tendsto B atTop atTop ∧
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      ∀ L : ℕ, (B t₀)^2 ≤ (L:ℝ) →
        let A := B (T L)
        t₀ ≤ T L ∧ 0 < A ∧ A^2 = (L:ℝ) ∧ A = Real.sqrt (L:ℝ) ∧
          (∀ s : ℝ, t₀ ≤ s → s ≤ T L → B s ≤ A ∧ (B s)^2 ≤ (L:ℝ)) ∧
          ∀ v : ℝ → ℝ, (∀ t : ℝ, t₀ ≤ t → t * (v (1 / B t) - v 0) = B t) →
            let gap := v (1 / Real.sqrt (L:ℝ)) - v 0
            0 < gap ∧ A / T L = gap ∧ T L * gap = Real.sqrt (L:ℝ) ∧
              ∀ t : ℝ, t₀ ≤ t → ((B t)^2 = (L:ℝ) ↔ t = T L)

end TetrominoDeposition.Ring
