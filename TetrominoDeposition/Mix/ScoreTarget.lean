/-
Le Chen. Statement only: the centred score on the sticky clock, with
constants chosen before the sticky fraction. Book, Chapter 14, for positive fractions:
L:power-score (with E:power-score-mgf and E:power-bias), L:power-ring-score, E:power-bond,
E:power-path-exp.
-/
module

public import TetrominoDeposition.Ages.ScoreInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Mix

open Ages

/-- The constant D of L:power-ring-score. It does not contain the fraction. -/
def stickyGain (U : ℝ) : ℝ := 1 + 2 * (4 * (Real.exp 1 + 1) + U)

/-- **Unit F1, statement only.** For each bound U on the slopes the constant C is
chosen first and serves every positive fraction and every realization. The other constants
are explicit in U. Ages and slopes are those of the sticky clock, and X.score 0 s u 0 is
G_s(u,0) of E:power-score, X.speed is g and X.mean s u is m_s(u). X.gradient 0 s u y is the
height difference across the edge from y to y+1, with the slope u included (E:power-bond). -/
def UniformScore.{v} : Prop :=
  ∀ U : ℝ, 0 ≤ U → ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
    let D := stickyGain U
    (∀ (u s : ℝ) (y : ℤ), 0 ≤ s → Integrable (X.gradient 0 s u y) X.law ∧
      (∫ ω, |X.gradient 0 s u y ω| ∂X.law) ≤ 4 * (Real.exp 1 + 1) + |u|) ∧
    (∀ u : ℝ, |u| ≤ U →
      (∀ r s : ℝ, 0 ≤ r → r ≤ s →
        0 ≤ X.mean s u - X.mean r u ∧ X.mean s u - X.mean r u ≤ D * (s - r)) ∧
      (∀ s θ : ℝ, 0 ≤ s → |θ| ≤ 1 / (2 * D) → ∀ y : ℤ,
        let Y := fun ω => Real.exp (θ * (X.score 0 s u y ω - X.mean s u))
        Integrable Y X.law ∧ (∫ ω, Y ω ∂X.law) ≤ Real.exp ((1 + D ^ 2) * θ ^ 2 * s)) ∧
      Tendsto (fun s : ℝ => X.mean s u / s) atTop (𝓝 (X.speed u)) ∧
      (∀ s : ℝ, 0 ≤ s → X.mean s u ≤ s * X.speed u) ∧
      ∀ s : ℝ, 1 ≤ s → s * X.speed u - X.mean s u ≤ C * √(s * Real.log (2 + s))) ∧
    ConvexOn ℝ Set.univ X.speed ∧ (∀ u w : ℝ, |X.speed u - X.speed w| ≤ |u - w|) ∧
    (∀ u : ℝ, X.speed (-u) = X.speed u ∧ |u| ≤ X.speed u) ∧
    X.speed 0 ≤ 1 + 8 * (Real.exp 1 + 1)

/-- **Unit F1, second statement only.** The bounds read by the units of `Ages`, with one pair of
constants for all positive fractions. `Ages.ScoreBoundsSupply` chooses them after the fraction.
Its last clause is the tail over all reachable starts, from E:power-path-exp. -/
def UniformScoreBounds.{v} : Prop :=
  ∀ a : ℝ, 0 < a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.ScoreBounds a c C

end TetrominoDeposition.Mix
