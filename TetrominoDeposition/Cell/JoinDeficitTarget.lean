/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionTarget
public import TetrominoDeposition.Cell.JunctionTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- The short extension fraction and both cutoffs precede the
choice of a marked space. The conclusion covers both height regimes. -/
def JoinDeficit.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ a c : ℝ, 0 < a → 0 < c →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ᶠ H : ℕ in atTop,
        ∀ᶠ X : ℝ in atTop, ∀ T L : Time, (T:ℝ) = X → (L:ℝ) = (2-η)*X →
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
                let D := fun t : Time => (t:ℝ)*g u - ∫ ω, F t ω ∂P
                2*D T ≤ D L + heightScale h g a u T 1/20

end TetrominoDeposition.Cell
