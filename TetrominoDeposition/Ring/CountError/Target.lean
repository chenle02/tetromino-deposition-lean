/-
Le Chen. Row 6C: the line-scale limit of T:rc-scales. Book, Chapter 17 (E:rc-noise).
-/
module

public import TetrominoDeposition.Ring.ScaleEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring

open Graphical Crossover

/-- Row 6C. On one flat line solution whose variance is comparable to
W(t) = B(t)² and grows at least like t^(1/2+η), the count error √t is small
against W(t): √t / B(t)² → 0. At a match (B T)² = L this reads √T / L → 0
as T → ∞, the form used early and late in 6E and 7D. -/
def CountError.{u} : Prop :=
  ∀ (α : unitInterval) (B : ℝ → ℝ), LineVarianceInput.{u} α B NoiseLower →
    Tendsto (fun t => Real.sqrt t / (B t)^2) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, ∀ (L : ℕ) (T : ℝ), S ≤ T → (B T)^2 = (L : ℝ) →
      Real.sqrt T / (L : ℝ) ≤ ε

end TetrominoDeposition.Ring
