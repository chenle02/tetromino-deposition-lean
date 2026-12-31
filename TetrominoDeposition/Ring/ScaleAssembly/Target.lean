/-
Le Chen. Assembly of the ring estimates in terms of the line scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CommonLimits.Target
public import TetrominoDeposition.Ring.MatchingRates.Target
public import TetrominoDeposition.Ring.VelocityTransfer.Target
public import TetrominoDeposition.Ring.ConditionalMatch.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring

open Graphical Crossover

namespace ScaleAssembly

/-- The ordered speed inequalities on one marked realization. -/
def gaps (α : unitInterval) (v : ℝ → ℝ) : Prop :=
  ∃ (L₀ : ℕ) (k K : ℝ), 0 < k ∧ k ≤ K ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      let μ := Cell.cellLaw α
      let l := (L : ℝ)
      let small := l * launchSpeed L μ
      let large := ((2*L : ℕ) : ℝ) * launchSpeed (2*L) μ
      let gap := v (1 / Real.sqrt l) - v 0
      k * gap ≤ large - small ∧ large - small ≤ v 0 - small ∧ v 0 - small ≤ K * gap

/-- The stationary law and the Poisson table after law transfer.
One pair of factors serves both conclusions at every large match. -/
def poisson.{u} (α : unitInterval) (B : ℝ → ℝ) : Prop :=
  ∃ (L₀ : ℕ) (s k K : ℝ), 0 < k ∧ k ≤ K ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ T : ℝ, s ≤ T → (B T)^2 = (L:ℝ) →
      let μ := Cell.cellLaw α
      (∃ π : Measure (Surface L), Stationary μ π ∧ TimeStationary μ π ∧
        Integrable widthSq π ∧ bounds k K (saturated π) (L:ℝ)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Stream L), IID P (letterLaw L μ) Z →
      ∀ (t : Time) (J : Ω → ℕ), Measurable J → IndepFun J Z P →
        HasLaw J (poissonMeasure (L*t)) P → s ≤ (t:ℝ) →
        ScaleTable P (fun ω => height (Z ω) (J ω)) B T t k K

/-- The fixed-count table from row 6G, with its own cutoffs and factors. -/
def fixed.{u} (α : unitInterval) (B : ℝ → ℝ) : Prop :=
  ∃ (L₀ : ℕ) (s k K : ℝ), 0 < k ∧ k ≤ K ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ T : ℝ, s ≤ T → (B T)^2 = (L:ℝ) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Z : Ω → Stream L), IID P (letterLaw L (Cell.cellLaw α)) Z →
      ∀ n : ℕ, s ≤ (n:ℝ)/L →
        ScaleTable P (fun ω => height (Z ω) n) B T ((n:ℝ)/L) k K

end ScaleAssembly

/-- Row 7D. Use the same fraction and line scale throughout.
Choose one match and one rate per width before all caller experiments. -/
def ScaleAssembly.{u} : Prop :=
  ConditionalMatch → CommonLimits.{u} → MatchingRates.{u} → VelocityTransfer.{u,u} →
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (B : ℝ → ℝ) (t₀ a R : ℝ), Box.firstRatios B t₀ a R →
      Tendsto (fun t => Real.sqrt t / (B t)^2) atTop (𝓝 0) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M)
        (∀ t : ℝ, t₀ ≤ t → t * (v (1 / B t) - v 0) = B t) →
        ScaleAssembly.gaps α v → ScaleAssembly.poisson.{u} α B →
        ScaleAssembly.fixed.{u} α B → ScaleEstimates.{u} α B

end TetrominoDeposition.Ring
