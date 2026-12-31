/-
Le Chen. Reader and copy obligations for the moving strip. Book, Chapter 16 (E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinementTarget
public import TetrominoDeposition.Cell.AvoidStripsTarget

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace TetrominoDeposition.Cell.PhysicalConfinement
open Graphical Chord

def excluded (t : Time) (z b ζ : ℝ) (i : ℤ) : Set Time :=
  {r | 4 * ζ * b ^ 2 < |(i : ℝ) - z - modBackAge 0 t r * b ^ 2 / (t : ℝ)|}

def StripReader : Prop :=
  ∀ (t : Time), 0 < (t : ℝ) → ∀ (z v₀ b ζ K : ℝ), 0 < b → 0 < ζ →
    ∃ F : Counts × Bits → ℝ, Measurable F ∧
      (∀ X, good X.1 →
        IsGreatest (physicalStripValues X.1 (marks X.2) 0 t z v₀ b ζ K) (F X)) ∧
      (∀ X Y, good X.1 → good Y.1 → sameExterior t (excluded t z b ζ) X Y → F X = F Y)

def StripCopies.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ (w t : Time) (v₀ b ζ K : ℝ), 0 < (t : ℝ) → 0 < b → 0 < ζ → 1 < ζ * b ^ 2 →
      let k : ℤ := ⌈9 * ζ * b ^ 2⌉
      ∃ Y : ℝ → Ω → ℝ, ∀ z : ℝ,
        Measurable (Y z) ∧
        (∀ᵐ ω ∂P, IsGreatest
          (physicalStripValues (N ω) (marks (M ω)) w t z v₀ b ζ K) (Y z ω)) ∧
        IndepFun (Y z) (Y (z + k)) P ∧ IdentDistrib (Y z) (Y (z + k)) P P

end TetrominoDeposition.Cell.PhysicalConfinement
