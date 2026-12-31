/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.StreamsTarget
public import TetrominoDeposition.Cell.DepthTarget
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Retain just the sticky arrivals. Every such arrival has three
choices, including the stay. Each list is in backward time order. -/
def stickyPaths (n : Counts) (b : Bits) (s t : Time) (y : ℤ) :=
  routes (stream true n b) (marks (fun _ => true)) s t y

/-- Number of distinct completed sticky paths with k choices. -/
def stickyCount (n : Counts) (b : Bits) (s t : Time) (y : ℤ) (k : ℕ) : ℕ :=
  {p ∈ stickyPaths n b s t y | p.1.length = k}.ncard

/-- Use all launches, including supported stays, in the length.
The reward includes a tilt, in physical units without centring. -/
def pathMass (y : ℤ) (u z : ℝ) (p : List ℤ × ℤ × ℤ) :=
  Real.exp (z * (p.1.length + |(p.2.2:ℝ) + u * ((p.2.1:ℝ) - y)|))

/-- The first count uses the sticky clock. The exponential envelope
controls the whole finite sum over the original paths simultaneously
for all bounded tilts, and any subset of paths. -/
def PathCounts.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    ∀ (s t : Time), s ≤ t → ∀ y : ℤ,
    let d := (t:ℝ) - s
    let a := (α:ℝ) * d
    (∀ᵐ ω ∂P, (stickyPaths (N ω) (B ω) s t y).Finite) ∧
    (∀ k : ℕ,
      let C := fun ω => (stickyCount (N ω) (B ω) s t y k:ℝ)
      let A := {ω | ∃ p ∈ stickyPaths (N ω) (B ω) s t y, k ≤ p.1.length}
      Integrable C P ∧ (∫ ω, C ω ∂P) = Real.exp (-a) * (3*a)^k / k.factorial ∧
      NullMeasurableSet A P ∧ P.real A ≤ (3*a)^k / k.factorial) ∧
    ∀ U z : ℝ, 0 ≤ U → 0 ≤ z →
      ∃ M : S → ℝ, Integrable M P ∧
        (∫ ω, M ω ∂P) ≤ Real.exp (Real.exp (3 + z*(2+U)) * (3*d)) ∧
        ∀ᵐ ω ∂P, ∀ u : ℝ, |u| ≤ U → ∀ F : Finset (List ℤ × ℤ × ℤ),
          (F : Set _) ⊆ routes (N ω) (marks (B ω)) s t y →
          ∑ p ∈ F, pathMass y u z p ≤ M ω

end TetrominoDeposition.Cell
