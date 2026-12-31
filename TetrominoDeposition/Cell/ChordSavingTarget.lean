/-
Le Chen. One strict chord gives a smaller fluctuation power. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- P:power-chord at one positive fraction, in physical time. The saving
and the constant precede the choice of a marked space. The band of
slopes is the one of the book. -/
def ChordSaving.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ z ω : ℝ, 0 < z → 0 < ω → ω < 1 →
      ∃ γ C : ℝ, 0 < γ ∧ γ < 1/2 ∧ 0 < C ∧
        ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          let g := velocity P N (marks ∘ M)
          g z - g 0 ≤ (α:ℝ)*(1-ω)*z →
          ∀ t : Time, 1 ≤ (t:ℝ) → ∀ u : ℝ, |u| ≤ ω*z/8 → ∀ y : ℤ,
            let X := scoreError P N M t u y
            Integrable (fun x => (X x)^4) P ∧
              (∫ x, (X x)^4 ∂P) ≤ (C*(t:ℝ)^(1/2-γ))^4

end TetrominoDeposition.Cell
