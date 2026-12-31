/-
Le Chen. Per-launch variance rate and bounded mean error. Book, Chapters 1 and 7.
-/
module

public import TetrominoDeposition.Ring.InvariantTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

def meanArea (μ : Measure Mark) := ∫ g, ((piece g.1).card : ℝ) ∂μ
def meanWidth (μ : Measure Mark) := ∫ g, (Landing.width g : ℝ) ∂μ

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

def originColumn (Z : Ω → Stream L) (n : ℕ) (ω : Ω) := height (Z ω) n 0

def CountRate (P : Measure Ω) (Z : Ω → Stream L) (γ σ₂ C : ℝ) : Prop :=
  (∀ n : ℕ, MemLp (originColumn Z n) 2 P ∧
    |(∫ ω, originColumn Z n ω ∂P) - n*γ| ≤ C) ∧
  Tendsto (fun n : ℕ => variance (originColumn Z n) P / n) atTop (𝓝 σ₂)

/-- The per-launch speed γ is v_L / L by FixedSpeeds.
The constant and rate are common to all IID streams for this L and jar. -/
def CountHeightRate.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    0 < interactionMass μ →
      let γ := launchSpeed L μ
      meanArea μ / (L:ℝ) ≤ γ ∧
      meanWidth μ ^ 2 / (L:ℝ) ≤ meanArea μ ^ 2 / (L:ℝ) ∧
      meanArea μ ^ 2 / (L:ℝ) ≤ (L:ℝ) * γ ^ 2 ∧
      ∃ σ₂ C : ℝ, 0 ≤ σ₂ ∧ 0 ≤ C ∧
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
          (Z : S → Stream L), IID P (letterLaw L μ) Z → CountRate P Z γ σ₂ C

end TetrominoDeposition.Ring
