/-
Le Chen. T:sh-order. Comparing durations for the supported square. V3 of
P:sh-variance, E:sh-variance-4. Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh

open Graphical

universe u

namespace Duration

/-- The positive root from V2. The width is w(t) = b(t)². -/
def Root (g b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → 0 < b t ∧ t * (g (1 / b t) - g 0) = b t

/-- The physical height at column zero from flat data, in units of the square. -/
def column {Ω : Type*} (N : Ω → Counts) (t : Time) (ω : Ω) : ℝ :=
  2 * max (anchorScore N t 0 (-1) ω) (anchorScore N t 0 0 ω)

/-- Each of the three fluctuations is compared directly with b(t). -/
def Heights (b : ℝ → ℝ) (c C t₀ : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t : ℝ) →
      let F := anchorScore N t 0 0
      let H := column N t
      MemLp F 2 P ∧ MemLp H 2 P ∧
      c * b t ≤ anchorMad P N t 0 ∧ anchorMad P N t 0 ≤ C * b t ∧
      c * b t ≤ √(variance F P) ∧ √(variance F P) ≤ C * b t ∧
      c * b t ≤ √(variance H P) ∧ √(variance H P) ≤ C * b t

/-- Eventual upper bound on the physical variance, uniform in the clocks. -/
def VarianceUpper : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, T ≤ (t : ℝ) →
        variance (column N t) P ≤ C * (t : ℝ) ^ (2 / 3 : ℝ)

/-- Eventual lower bound on the physical variance with its own positive constant. -/
def VarianceLower : Prop :=
  ∃ c T : ℝ, 0 < c ∧ 1 ≤ T ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, T ≤ (t : ℝ) →
        c * (t : ℝ) ^ (2 / 3 : ℝ) ≤ variance (column N t) P

def QuadraticUpper (f : ℝ → ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x : ℝ, |x| ≤ δ → f x - f 0 ≤ C * x ^ 2

def QuadraticLower (f : ℝ → ℝ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ x : ℝ, |x| ≤ δ → c * x ^ 2 ≤ f x - f 0

end Duration

open Duration

/-- V3 of P:sh-variance. The same anchor speed g and physical speed vμ serve all clocks.
The upper ratio has coefficient one. The upper and lower comparisons at exponent 2/3
are separate equivalences, each in both anchor and physical speed units. -/
def AnchorDurations : Prop :=
  ∃ g vμ : ℝ → ℝ,
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
        anchorSpeed P N = g ∧ Cell.velocity P N (fun _ _ => (10, false)) = vμ) ∧
    (∀ x : ℝ, vμ x - vμ 0 = 2 * (g (x / 2) - g 0)) ∧
    (∃ b : ℝ → ℝ, Root g b) ∧
    (∃ a₀ c C t₀ : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ t₀ ∧
      ∀ b : ℝ → ℝ, Root g b →
        (∀ s t : ℝ, t₀ ≤ s → s ≤ t →
          c * (t / s) ^ a₀ ≤ b t / b s ∧ b t / b s ≤ (t / s) ^ (1 / 2 : ℝ)) ∧
        Heights.{u} b c C t₀) ∧
    (VarianceUpper.{u} ↔ QuadraticUpper g) ∧
    (VarianceLower.{u} ↔ QuadraticLower g) ∧
    (VarianceUpper.{u} ↔ QuadraticUpper vμ) ∧
    (VarianceLower.{u} ↔ QuadraticLower vμ)

end TetrominoDeposition.Sh
