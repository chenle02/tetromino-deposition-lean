/-
Le Chen. Physical variance comparison and the score moments for shortfall. Book, Chapters 15
and 16.
-/
module

public import TetrominoDeposition.Cell.DirectionTarget
public import TetrominoDeposition.Endgame.LocalPaths

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

/-- The stationary profile is evolved on the same clocks as flat data,
from an independent initial state. Use only its lower spatial roughness
and the one-gradient comparison with flat data. -/
def TwoProfileBounds (α : unitInterval) (B : ℝ → ℝ) : Prop :=
  ∃ (σ : Measure (Profile ℝ)) (_ : IsProbabilityMeasure σ) (c C t₀ : ℝ),
    0 < c ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, t₀ ≤ (t:ℝ) →
        let G := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i p.2
        let H := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i 0
        (∀ m : ℕ, 1 ≤ m →
          Integrable (fun p => G m p - G 0 p) (P.prod σ) ∧
          c * Real.sqrt m ≤ (∫ p, |G m p - G 0 p| ∂P.prod σ)) ∧
        ∀ i : ℤ,
          let Z := fun p => (G (i+1) p - G i p) - (H (i+1) p - H i p)
          Integrable Z (P.prod σ) ∧ (∫ p, |Z p| ∂P.prod σ) ≤ C / B t

/-- The same constants work before choosing the space or a flat solution.
The first clause supplies the one-point estimates for shortfall. The
second gives the real-time variance comparison used by DyadicOrder. -/
def FixedVariance : Prop :=
  ∀ (α : unitInterval) (v B : ℝ → ℝ), 0 < (α:ℝ) → Tendsto B atTop atTop →
    DirectionBounds.{u} α v B → TwoProfileBounds.{u} α B →
    ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ t₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        (∀ t : Time, t₀ ≤ (t:ℝ) → ∀ y : ℤ,
          let S := scoreFromZero N (marks ∘ M) .output 0 y t
          let X := fun ω => S ω - (t:ℝ) * velocity P N (marks ∘ M) 0
          Integrable S P ∧ c * B t ≤ (∫ ω, |S ω - ∫ w, S w ∂P| ∂P) ∧
          Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) ≤ C * B t ^ 2) ∧
        ∀ H : Ω → ℤ → Time → ℕ, FlatSolution P N M H →
          ∀ t : ℝ, t₀ ≤ t →
            let Y := fun ω => (H ω 0 t.toNNReal : ℝ)
            MemLp Y 2 P ∧ c * B t ^ 2 ≤ variance Y P ∧ variance Y P ≤ C * B t ^ 2

end TetrominoDeposition.Cell
