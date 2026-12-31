/-
Le Chen. Statement only: limits in the fraction at a fixed duration, and
continuity of the speed, on all of [0,1]. Book, Chapter 14, L:power-score, last sentence and
the continuity of g.
-/
module

public import TetrominoDeposition.Mix.OrderTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

/-- G ω v y s is the score G_s(v,y) of E:power-score at fraction α, for all slopes v and sites
y on the same clocks. The value v y of the initial line at the output y is subtracted. For α > 0
the mean S reward is subtracted too. For α = 0 the heights are those of the Brownian model. -/
def IsScoreField {Ω : Type*} [MeasurableSpace Ω] (α : unitInterval) (P : Measure Ω)
    (G : Ω → ℝ → ℤ → ℝ≥0 → ℝ) : Prop :=
  (0 < (α : ℝ) ∧ ∃ N B, ∃ H : ℝ → Ω → ℤ → ℝ≥0 → ℝ, MarkedClocks α P N B ∧
    (∀ v, LineHeights P N B (v / √(α : ℝ)) (H v)) ∧
    ∀ ω v y s, G ω v y s = √(α : ℝ) * H v ω y (s / unitInterval.toNNReal α) - v * y -
      √(α : ℝ) * (1 - α) * s / α) ∨
  ((α : ℝ) = 0 ∧ ∃ N W, ∃ H : ℝ → Ω → ℤ → ℝ≥0 → ℝ, BrownianClocks P N W ∧
    (∀ v, BrownianHeights P N W v (H v)) ∧
    ∀ ω v y s, G ω v y s = H v ω y s - v * y)

/-- **L:power-score, last sentence.** Along every sequence of fractions with a limit in [0,1],
the scores at finitely many slopes and sites and one duration converge jointly, tested against
every continuous function of polynomial growth. This is convergence in law and of all moments. -/
def ScoreLimits : Prop :=
  ∀ (α : ℕ → unitInterval) (β : unitInterval), Tendsto α atTop (𝓝 β) →
    ∀ (S : ℕ → Type u) [∀ n, MeasurableSpace (S n)] (P : ∀ n, Measure (S n))
      [∀ n, IsProbabilityMeasure (P n)] (G : ∀ n, S n → ℝ → ℤ → ℝ≥0 → ℝ),
      (∀ n, IsScoreField (α n) (P n) (G n)) →
    ∀ (S' : Type u) [MeasurableSpace S'] (Q : Measure S') [IsProbabilityMeasure Q]
      (G' : S' → ℝ → ℤ → ℝ≥0 → ℝ), IsScoreField β Q G' →
    ∀ (m : ℕ) (v : Fin m → ℝ) (y : Fin m → ℤ) (s : ℝ≥0) (F : (Fin m → ℝ) → ℝ),
      Continuous F → (∃ (C : ℝ) (p : ℕ), ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ p) →
      (∀ n, Integrable (fun ω => F fun i => G n ω (v i) (y i) s) (P n)) ∧
      Integrable (fun ω => F fun i => G' ω (v i) (y i) s) Q ∧
      Tendsto (fun n => ∫ ω, F (fun i => G n ω (v i) (y i) s) ∂P n) atTop
        (𝓝 (∫ ω, F (fun i => G' ω (v i) (y i) s) ∂Q))

/-- **L:power-score, continuity of g in (α, u).** The speeds exist at every fraction in [0,1]
and are jointly continuous in the fraction and the slope. -/
def SpeedContinuous : Prop :=
  ∃ g : unitInterval → ℝ → ℝ, (∀ α, ScoreSpeed.{u} α (g α)) ∧
    Continuous fun p : unitInterval × ℝ => g p.1 p.2

/-- **Unit E3.** -/
def FractionLimits : Prop := ScoreLimits.{u} ∧ SpeedContinuous.{u}

end TetrominoDeposition.Mix
