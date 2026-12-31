/-
Le Chen. Conditional local estimates for a one-cell deposit on the line. Book, Chapter 16. The
book credits Sections 33, 38 and 39 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Endgame.LocalInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Large integer horizon t. Each bound is uniform in real physical time s
and in the terminal site. The errors in the last clause are in height units. -/
def LocalBounds (P : Measure Ω) (D : LocalData Ω) (μ : Gaussian.Law) : Prop :=
  (∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    ∀ s : Time, s ≤ 2 * (t : Time) → ∀ y : ℤ,
      Moment (P.prod μ) (D.gain s y) q C (D.B t)) ∧
  (∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    ∀ s : Time, s ≤ 2 * (t : Time) → ∀ (y : ℤ) (m : ℝ), 1 ≤ m →
      (P.prod μ).real (D.exits .start s y (m * D.width t)) ≤ C * m ^ (-M)) ∧
  ∀ c ε q M : ℝ, 0 < c → 0 < ε → 1 ≤ q → 0 < M →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      ∀ s : Time, s ≤ 2 * (t : Time) → ∀ (y : ℤ) (m : ℝ),
      c * (t : ℝ) ^ ε ≤ m → ∀ k : Cut,
        (P.prod μ).real (D.exits k s y (m * D.width t)) ≤ C * (t : ℝ) ^ (-M) ∧
        Moment (P.prod μ) (D.loss k s y (m * D.width t)) q C ((t : ℝ) ^ (-M))

/-- L:tt-local. The independent profile may be the spatial law P of the book
or any Gaussian.Walk ν d with d > 0. Both supply Oscillation separately. -/
def ConditionalLocal.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (D : LocalData S), MarkedClocks α P D.N D.A →
      D.v = velocity P D.N (marks ∘ D.A) 0 →
      Scales D → TerminalPenalty P D → FlatTails P D →
      ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], Oscillation μ → LocalBounds P D μ

end TetrominoDeposition.Endgame
