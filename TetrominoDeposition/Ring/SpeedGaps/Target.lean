/-
Le Chen. The two speed gaps at every large match. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalMatch.Target
public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Ring.SpeedTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical

/-- The two inequalities of E:rc-loss. The constants are uniform in
width and realization. For each large width there is a match, and every
such match gives the same scale under the physical inverse identity. -/
def SpeedGaps.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ C₁ p₁ C₃ p₃ : ℝ, 0 < C₁ → 0 < p₁ → 0 < C₃ → 0 < p₃ →
    ∃ (L₀ : ℕ) (k K : ℝ), 6 ≤ L₀ ∧ 0 < k ∧ k ≤ K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M)
        Box.fullPenalty P N M (v 0) B t₀ F c → Box.lineShortfall P N M (v 0) B δ t₁ p →
        Box.fullJoin P N M (v 0) B 1 C₁ p₁ → Box.fullJoin P N M (v 0) B 3 C₃ p₃ →
        let μ := Cell.cellLaw α
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          let l := (L : ℝ)
          let small := l * launchSpeed L μ
          let large := ((2*L : ℕ) : ℝ) * launchSpeed (2*L) μ
          (∃ T : ℝ, t₀ ≤ T ∧ (B T)^2 = l) ∧
          (∀ T : ℝ, t₀ ≤ T → (B T)^2 = l →
            k * (Real.sqrt l / T) ≤ large - small ∧ large - small ≤ v 0 - small ∧
              v 0 - small ≤ K * (Real.sqrt l / T)) ∧
          ((∀ t : ℝ, t₀ ≤ t → t * (v (1 / B t) - v 0) = B t) →
            let κ := v (1 / Real.sqrt l) - v 0
            k * κ ≤ large - small ∧ large - small ≤ v 0 - small ∧ v 0 - small ≤ K * κ)

end TetrominoDeposition.Ring
