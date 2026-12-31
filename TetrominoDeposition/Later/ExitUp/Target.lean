/-
Le Chen. T:exit-up, the first small exit is upward. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.OrderTarget

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover

universe u

/-- One realization at the given fraction supplies the entire physical
variance curve. The initial heights are zero on the integer line. -/
def IsPhysicalVariance (α : unitInterval) (V : ℝ≥0 → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) (H : Ω → ℤ → ℝ≥0 → ℕ),
      MarkedClocks α P N B ∧ FlatSolution P N B H ∧
      ∀ t, V t = variance (fun ω => (H ω 0 t : ℝ)) P

/-- Variance on the sticky clock at fraction zero. At an update the
Brownian model takes the maximum of the three pre-update heights. -/
def IsBrownianVariance (U : ℝ≥0 → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ (N : Ω → ℤ → ℝ≥0 → ℕ) (W H : Ω → ℤ → ℝ≥0 → ℝ),
      Mix.BrownianClocks P N W ∧ Mix.BrownianHeights P N W 0 H ∧
      ∀ s, U s = variance (fun ω => H ω 0 s) P

/-- The variance divided by elapsed time, extended to one at zero. -/
def varianceRatio (V : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := if t = 0 then 1 else V t / t

/-- The first departure in either direction, in physical time.
The infimum of the empty set in ℝ≥0∞ is infinity. -/
def bandExit (V : ℝ≥0 → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | 0 < t ∧ ε ≤ |varianceRatio V t - 1|})

/-- The first downward departure, with the same convention. -/
def lowerExit (V : ℝ≥0 → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | 0 < t ∧ varianceRatio V t ≤ 1 - ε})

/-- T:exit-up. The models may live on different probability spaces.
The small-exit inverse is unique only in the stated interval.
The lower bound on the downward exit has the larger tolerance range. -/
def ExitUp : Prop :=
  ∀ (V : unitInterval → ℝ≥0 → ℝ) (U : ℝ≥0 → ℝ),
    (∀ α : unitInterval, 0 < (α : ℝ) → IsPhysicalVariance.{u} α (V α)) →
    IsBrownianVariance.{u} U →
    let a : ℝ := Real.sqrt 3 / (4 * Real.pi)
    let s₀ : ℝ≥0 := 1 / 400
    let R₀ := varianceRatio U
    StrictMonoOn R₀ (Ioc 0 s₀) ∧
    (∀ s ∈ Ioc 0 s₀, |R₀ s - 1 - a * s| ≤ (32 / 3 : ℝ) * (s : ℝ) ^ 2) ∧
    (∃ r : ℝ → ℝ≥0,
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4000 →
        r ε ∈ Ioo 0 s₀ ∧ R₀ (r ε) = 1 + ε ∧
        (∀ s ∈ Ioo 0 s₀, R₀ s = 1 + ε → s = r ε) ∧
        (∀ᶠ α in 𝓝[>] (0 : unitInterval), ∃ t : ℝ≥0, 0 < t ∧
          bandExit (V α) ε = (t : ℝ≥0∞) ∧ V α t / t = 1 + ε) ∧
        Tendsto (fun α : unitInterval => ENNReal.ofReal (α : ℝ) * bandExit (V α) ε)
          (𝓝[>] 0) (𝓝 (r ε : ℝ≥0∞))) ∧
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε => (r ε : ℝ) - ε / a) (fun ε => ε ^ 2)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ z : ℝ, 0 < z ∧ (1 - Real.exp (-z)) / z = 1 - ε ∧
        (∀ y : ℝ, 0 < y → (1 - Real.exp (-y)) / y = 1 - ε → y = z) ∧
        ENNReal.ofReal (max (s₀ : ℝ) z) ≤
          liminf (fun α : unitInterval => ENNReal.ofReal (α : ℝ) * lowerExit (V α) ε)
            (𝓝[>] 0)

end TetrominoDeposition.Later.Crossover
