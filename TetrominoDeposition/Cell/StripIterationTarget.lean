/-
Le Chen. The smaller median tail bound, L:power-median. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripChoicesTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- For a fixed positive fraction and margin parameters, choose the
integer scale and then the time cutoff before the clock space.
The conclusion bounds each positive threshold in the median test. -/
def StripIteration.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ a c : ℝ, 0 < a → 0 < c → ∀ᶠ H : ℕ in atTop,
      let A := base H
      let q := momentOrder H
      ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          let g := velocity P N (marks ∘ M)
          leftRate g a < (α:ℝ) →
          (∀ d ∈ Ioc (0:ℝ) 1, leftRate g a+c*d^2 ≤ leftRate g (a+d)) →
          ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
          let h := powers H K ζ
          K ∈ usable P N M h a q →
          ∀ u : ℝ, |u| < a → heightScale h g a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
            let F := scoreFromZero N (marks ∘ M) .output u 0 T
            ∀ m : ℝ, isMedian P F m → ∀ x : ℝ, 0 < x →
              x*(P.real {ω | x < |F ω-m|})^(1/q)/envelope h g a u T x ≤ A⁻¹

end TetrominoDeposition.Cell
