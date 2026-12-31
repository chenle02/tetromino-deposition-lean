/-
Le Chen. Spatial oscillation from moments of increments. Book, Chapter 16. See Chapter 15.
-/
module

public import TetrominoDeposition.Endgame.LocalInputs

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

/-- K bounds the moment itself, uniformly in the left endpoint. -/
def SpatialMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Profile ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 4 ≤ p → ∀ y : ℤ, ∀ m : ℕ, 1 ≤ m →
    Moment P (fun ω => X ω (y + m) - X ω y) p (K p) (Real.sqrt m)

/-- Choose constants before the clocks, age, profile law and center.
Use X for the flat field at any age and the identity for a law of profiles. -/
def SpatialOscillation : Prop :=
  (∀ (K : ℕ → ℝ) (q : ℝ), 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Profile ℝ), SpatialMoments P X K →
      ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ,
        Moment P (fun ω => Gaussian.oscillation n y (X ω)) q C (Real.sqrt n)) ∧
  (∀ (K : ℕ → ℝ) (μ : Gaussian.Law) [IsProbabilityMeasure μ],
    SpatialMoments μ id K → Oscillation μ) ∧
  (∀ (D : ℝ≥0) (q : ℝ), 1 ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν D →
      (∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, Moment ν (Gaussian.oscillation n y) q C (Real.sqrt n)) ∧
      Oscillation ν)

end TetrominoDeposition.Cell
