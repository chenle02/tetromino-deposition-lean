/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14
(E:power-mean-tail).
-/
module

public import TetrominoDeposition.Cell.StripIterationTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- The same constant works for all sufficiently large H. The time
cutoff precedes the choice of clocks, multiplier and regularization.
There is no upper bound on the height scale in this statement. -/
def MeanTail.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ a c : ℝ, 0 < a → 0 < c → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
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
          ∀ u : ℝ, |u| < a →
            let S := heightScale h g a u T 1
            let F := scoreFromZero N (marks ∘ M) .output u 0 T
            let m := ∫ ω, F ω ∂P
            Integrable F P ∧ Integrable (fun ω => (F ω - m)^4) P ∧
            (∫ ω, (F ω - m)^4 ∂P) ≤ (C * A⁻¹ * S)^4 ∧
            ∀ x : ℝ, 0 < x →
              x*(P.real {ω | x < |F ω-m|})^(1/q)/envelope h g a u T x ≤
                C * A^(-1+h.ε)

end TetrominoDeposition.Cell
