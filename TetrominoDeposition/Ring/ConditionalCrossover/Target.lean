/-
Le Chen. Conditional crossover at a fixed positive sticky fraction. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Crossover

/-- Row 8C. Use the ring estimates and the flat line variance bounds
at the same α and B. Keep one match, one rate per launch and a common
stationary law at each circumference, before all caller experiments. -/
def ConditionalCrossover.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ B : ℝ → ℝ,
    ScaleEstimates.{u} α B → LineVarianceInput.{u} α B LinePower →
    InputsExist.{u} α ∧
    ∃ (L₀ : ℕ) (t₀ c C : ℝ), 6 ≤ L₀ ∧ 1 ≤ t₀ ∧ 0 < c ∧ c ≤ C ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        let μ := Cell.cellLaw α
        let l := (L : ℝ)
        let γ := launchSpeed L μ
        let small := l * γ
        let large := ((2*L : ℕ) : ℝ) * launchSpeed (2*L) μ
        t₀ ≤ l^(3/2:ℝ) ∧ ∃ T σ₂ : ℝ, t₀ ≤ T ∧ bounds c C T (l^(3/2:ℝ)) ∧
          bounds c C (large - small) (1/l) ∧
          (∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
            (N : S → Counts) (M : S → Cell.Bits), MarkedClocks α P N M →
            let v := Cell.velocity P N (Cell.marks ∘ M)
            T * (v (1 / Real.sqrt l) - v 0) = Real.sqrt l ∧
            bounds c C (v 0 - small) (1/l)) ∧
          (∃ π : Measure (Surface L), Stationary μ π ∧ TimeStationary μ π ∧
            Integrable widthSq π ∧ bounds c C (saturated π) l) ∧
          bounds c C (l * (σ₂ + γ^2)) (1 / Real.sqrt l) ∧
          bounds c C σ₂ (1 / l^(3/2:ℝ)) ∧
          experiments.{u} L α t₀ c C σ₂

end TetrominoDeposition.Ring
