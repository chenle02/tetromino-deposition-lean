/-
Le Chen. Stationary roughness in physical units. Book, Chapter 15 (E:fixed-rough).
-/
module

public import TetrominoDeposition.Cell.StationaryPhysicalTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- Eventual flat second moment at each fixed distance on this diagram.
The positive constant precedes n. The physical age threshold may depend on n. -/
def FlatIncrementLower {Ω : Type*} [MeasurableSpace Ω] (X : Ages.Diagram Ω) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∃ t₀ : ℝ, ∀ t : Time, t₀ ≤ (t : ℝ) →
    let H := fun i => scoreFromZero X.N (marks ∘ X.B) .output 0 i t
    c * n ≤ ∫ ω, (H n ω - H 0 ω) ^ 2 ∂X.law

/-- Both upper estimates hold without the flat lower input.
Only the lower absolute moment requires it. -/
def StationaryMomentsSupply : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (X : Ages.Diagram Ω) (ν : Measure (Profile ℝ)),
    X.FlatLimit ν → StationaryPhysical X ν → FlatSpatialMoments.{u} X.α →
    let σ := physicalLaw X ν
    (∃ K : ℕ → ℝ, SpatialMoments σ id K) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Integrable (fun Y => Y n ^ 2) σ ∧ (∫ Y, Y n ^ 2 ∂σ) ≤ C * n) ∧
    (FlatIncrementLower X → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * Real.sqrt n ≤ ∫ Y, |Y n| ∂σ)

end TetrominoDeposition.Cell
