/-
Le Chen. The mean score is close to its drift. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- At every large duration the expected score falls short of the drift
by at most a tenth of the height scale. Both cutoffs precede the choice
of a marked space. -/
def BiasBound.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ a c : ℝ, 0 < a → 0 < c →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          let g := velocity P N (marks ∘ M)
          leftRate g a < (α:ℝ) →
          (∀ d ∈ Ioc (0:ℝ) 1, leftRate g a+c*d^2 ≤ leftRate g (a+d)) →
          ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable P N M h a (momentOrder H) →
            ∀ u : ℝ, |u| < a →
              let F := scoreFromZero N (marks ∘ M) .output u 0
              (T:ℝ)*g u - (∫ ω, F T ω ∂P) ≤ heightScale h g a u T 1/10

end TetrominoDeposition.Cell
