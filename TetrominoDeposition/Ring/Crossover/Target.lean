/-
Le Chen. T:rc-powers, the crossover at order L^(3/2). Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.RelaxationTarget
public import TetrominoDeposition.Ring.ClockRateTarget
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

namespace Crossover

/-- Both factors are common to all the estimates for a fixed sticky fraction. -/
def bounds (c C x scale : ℝ) : Prop := c * scale ≤ x ∧ x ≤ C * scale

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

/-- The three observables in book order. The two time ranges overlap
at L^(3/2). Here t is physical time under either clock. -/
def table (P : Measure Ω) (H : Ω → Surface L) (c C t : ℝ) : Prop :=
  let D := ∫ ω, widthSq (H ω) ∂P
  let V := variance (fun ω => H ω 0) P
  let U := variance (mean ∘ H) P
  let l := (L : ℝ)
  Integrable (widthSq ∘ H) P ∧ MemLp (fun ω => H ω 0) 2 P ∧ MemLp (mean ∘ H) 2 P ∧
    (t ≤ l^(3/2:ℝ) →
      bounds c C D (t^(2/3:ℝ)) ∧ bounds c C V (t^(2/3:ℝ)) ∧
      bounds c C U (t^(4/3:ℝ) / l)) ∧
    (l^(3/2:ℝ) ≤ t →
      bounds c C D l ∧ bounds c C V (t / Real.sqrt l) ∧
      bounds c C U (t / Real.sqrt l))

/-- Limits at fixed circumference. Divide by launches for fixed count
and by physical time for Poisson clocks. -/
def limits {ι : Type} [Preorder ι] (P : Measure Ω) (H : ι → Ω → Surface L)
    (denom : ι → ℝ) (rate : ℝ) : Prop :=
  Tendsto (fun i => variance (fun ω => H i ω 0) P / denom i) atTop (𝓝 rate) ∧
  Tendsto (fun i => variance (mean ∘ H i) P / denom i) atTop (𝓝 rate)

/-- The fixed-count assertion is independent of the choice of a clock.
The Poisson assertion uses only the joint law at each observation time. -/
def experiments.{u} (L : ℕ) [NeZero L] (α : unitInterval) (t₀ c C σ₂ : ℝ) : Prop :=
  let μ := Cell.cellLaw α
  let γ := launchSpeed L μ
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (Z : S → Stream L), IID P (letterLaw L μ) Z →
    let F := fun (n : ℕ) (ω : S) => height (Z ω) n
    (∀ n : ℕ, t₀ ≤ (n:ℝ) / L → table P (F n) c C ((n:ℝ) / L)) ∧
    limits P F (fun n => (n:ℝ)) σ₂ ∧
    ∀ N : Time → S → ℕ,
      (∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧ HasLaw (N t) (poissonMeasure (L*t)) P) →
      let H := fun (t : Time) (ω : S) => F (N t ω) ω
      (∀ t : Time, t₀ ≤ (t:ℝ) → table P (H t) c C (t:ℝ)) ∧
      limits P H (fun t => (t:ℝ)) ((L:ℝ) * (σ₂ + γ^2))

end Crossover

open Crossover

/-- T:rc-powers. The matching time is fixed by T κ(1/√L) = √L.
The constants precede the width and every clock realization.
The two rates are shared by a column and the spatial mean. -/
def Crossover.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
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
