/-
Le Chen. T:goe-flat, statement only: at each positive fraction the flat height at one column
converges in law to 4^(-1/3) X_GOE. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Goe.LawTarget
public import TetrominoDeposition.Goe.VarianceTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Goe

open Graphical Cell

universe u

/-- The conclusion of T:goe-flat with a law ρ in the place of the law of X_GOE: at every
positive fraction, for the speed v and the constants D and Λ of the book, on every marked
clock space. -/
def FlatLaw (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
    Mix.PhysicalSpeed.{u} α v → StepVarianceAt.{u} α D → ResponseAt.{u} α D Λ →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H → FlatConvergence P H (v 0) D Λ ρ

/-- **T:goe-flat.** The law of X_GOE exists, and the flat height converges to it. -/
def FlatLawTarget : Prop :=
  ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ), IsGoeLaw ρ ∧ FlatLaw.{u} ρ

end TetrominoDeposition.Goe
