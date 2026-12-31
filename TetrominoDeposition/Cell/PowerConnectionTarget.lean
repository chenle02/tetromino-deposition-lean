/-
Le Chen. Ordinary connections in a slab of the one-cell process. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentTarget
public import TetrominoDeposition.Ring.DyadicBox.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

universe u

/-- The path runs from x at time s to y at time t. The trace in
`Ring.Box.segment` reads from y back to x. The set V includes both
endpoints and every visited site. Either time endpoint may be included. -/
def ConnectedSlab (n : Counts) (M : Bits) (v : ℝ) (s₀ ℓ : Time) (i : ℤ)
    (W ε C : ℝ) : Prop :=
  ∀ x y : ℤ, |(x : ℝ) - i| ≤ W → |(y : ℝ) - i| ≤ W →
  ∀ s t : Time, s₀ ≤ s → t ≤ s₀ + ℓ → ε * ℓ ≤ (t : ℝ) - s →
  ∀ w : Set Time, Ioo s t ⊆ w → w ⊆ Icc s t →
    ∃ (q : ℤ) (V : Set ℤ), Ring.Box.segment n M s w y x q V ∧
      V ⊆ {z | |(z : ℝ) - i| ≤ C * ℓ} ∧ v * ((t : ℝ) - s) - ε * ℓ ≤ q

/-- L:power-connection. One local exceptional test for the entire slab,
chosen before the clock space, with constants depending only on α. -/
def PowerConnection (α : unitInterval) : Prop :=
  ∃ D₄ C c : ℝ, 0 < D₄ ∧ 1 ≤ C ∧ 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ℓ : Time, C * ε ^ (-D₄) ≤ (ℓ : ℝ) →
    ∀ W : ℝ, 0 ≤ W → W ≤ c * ε ^ 2 * ℓ → ∀ (s₀ : Time) (i : ℤ),
    ∃ F : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ i (C * ℓ)) F ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        let v := velocity P N (marks ∘ M) 0
        P.real {ω | fieldOf (N ω) (M ω) ∈ F} ≤ C * Real.exp (-(c * ε ^ D₄ * ℓ)) ∧
        ∀ᵐ ω ∂P, fieldOf (N ω) (M ω) ∉ F → ConnectedSlab (N ω) (M ω) v s₀ ℓ i W ε C

/-- F12e uses only the first estimate in F12a, with r = t. -/
def ConnectionFromSegment : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → PowerSegment.{u} α → PowerConnection.{u} α

end TetrominoDeposition.Cell
