/-
Le Chen. Squares of stationary and flat blocks on the same clocks. Book, Chapter 16
(P:tt-gaussian, averages of squares).
-/
module

public import TetrominoDeposition.Cell.GivenLawTarget
public import TetrominoDeposition.Cell.GaussianTarget
public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

/-- The profile drawn from σ and flat data evolve on the same clocks to time t.
The squares of their normalized increments over the j-th block of length l after x
differ in second norm by at most a constant times (√l / B(t))^(1/7); the bound
below is the square of this. C and t₁ precede the clock space, the time and the
block. -/
def BlockCompare (α : unitInterval) (B : ℝ → ℝ) (σ : Measure (Profile ℝ)) : Prop :=
  ∃ C t₁ : ℝ, 0 < C ∧ 1 ≤ t₁ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, t₁ ≤ (t:ℝ) → ∀ l : ℕ, 1 ≤ l → ∀ (x : ℤ) (j : ℕ),
        let G := fun (p : Ω × Profile ℝ) (i : ℤ) => height (N p.1) (M p.1) t i p.2
        let H := fun (p : Ω × Profile ℝ) (i : ℤ) => height (N p.1) (M p.1) t i 0
        let D := fun p => Gaussian.increment l x j (G p) ^ 2 -
          Gaussian.increment l x j (H p) ^ 2
        MemLp D 2 (P.prod σ) ∧
          (∫ p, D p ^ 2 ∂P.prod σ) ≤ C * (Real.sqrt l / B t) ^ ((2:ℝ)/7)

/-- Conditional on the comparison of gradients for σ, the invariance and moments
of σ, and the moments of flat increments. -/
def BlockCompareSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (B : ℝ → ℝ) (v₀ : ℝ) (σ : Measure (Profile ℝ)), Tendsto B atTop atTop →
    GivenProfileGradient.{u} α B σ → StationaryRoughness.{u} α v₀ σ →
    FlatSpatialMoments.{u} α → BlockCompare.{u} α B σ

end TetrominoDeposition.Cell
