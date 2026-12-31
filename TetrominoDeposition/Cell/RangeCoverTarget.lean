/-
Le Chen. The range of the flat height near a site, covered by local tests at dyadic radii.
Book, Chapter 15: the first local test of S:fixed-inputs, E:fixed-spatial, derived at from
L:power-local-cover. Statement only.
-/
module

public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply

universe u

/-- At any time a, if the flat height deviates from its value at the centre ζ
by more than 2ρ at some site within ρ of ζ, one of the tests fails. The e-th
test reads the last 2^e ρ units before a within 2^e ρ sites of ζ. The tests
are chosen before the clock space; the constants after om, before the time,
the centre and the radius. -/
def RangeCover (α : unitInterval) : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (a : Time) (ζ : ℤ) (ρ : ℕ), 1 ≤ ρ →
      ∃ Ψ : ℕ → Set ClockField,
        (∀ e, IsLocal (box a ((2:ℝ)^e * ρ).toNNReal ζ ((2:ℝ)^e * ρ)) (Ψ e)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          (∀ᵐ ω ∂P, (∃ j : ℤ, |j - ζ| ≤ ρ ∧
              2 * (ρ:ℝ) < |rest (N ω) (marks (B ω)) a j - rest (N ω) (marks (B ω)) a ζ|) →
            ∃ e, fieldOf (N ω) (B ω) ∈ Ψ e) ∧
          ∀ e, P.real {ω | fieldOf (N ω) (B ω) ∈ Ψ e} ≤
            C * Real.exp (-(c * ((2:ℝ)^e * ρ)^(1-om)))

/-- The local cover is the only input. -/
def RangeFromCover : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → LocalCover.{u} α → RangeCover.{u} α

end TetrominoDeposition.Cell
