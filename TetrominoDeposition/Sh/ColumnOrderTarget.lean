/-
Le Chen. T:sh-order. From the square's anchors to its columns, the last part of
P:sh-order. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.PathTarget
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- F_t(i): the anchor i at time t from the flat start, in units of two cells. -/
def flatAnchor (N : Ω → Counts) (t : Time) (i : ℤ) (ω : Ω) : ℝ := xi 1 (N ω) t 0 i

/-- H_t(i): the column i of the supported square at time t from the flat start, in cells. -/
def flatColumn (N : Ω → Counts) (t : Time) (i : ℤ) (ω : Ω) : ℝ :=
  ((flow raise (N ω) (fun _ => (10, false)) 0 0 t i : ℕ) : ℝ)

/-- Y is square integrable with variance between c t^(2/3) and C t^(2/3). -/
def OrderAt (P : Measure Ω) (Y : Ω → ℝ) (c C : ℝ) (t : Time) : Prop :=
  MemLp Y 2 P ∧ c * (t : ℝ) ^ (2 / 3 : ℝ) ≤ variance Y P ∧
    variance Y P ≤ C * (t : ℝ) ^ (2 / 3 : ℝ)

/-- The result of part 3 for the anchor at zero. The constants come before the clock space. -/
def AnchorOrder : Prop :=
  ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ t → OrderAt P (flatAnchor N t 0) c C t

/-- E:sh-variance-1 at distance one, for the second moment only and from some age on. -/
def AnchorStep : Prop :=
  ∃ K t₁ : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, t₁ ≤ t →
      let D := fun ω => flatAnchor N t (-1) ω - flatAnchor N t 0 ω
      MemLp D 2 P ∧ ∫ ω, D ω ^ 2 ∂P ≤ K

/-- The comparison of the two standard deviations at one fixed age. -/
def ColumnDeviation : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time,
      let F := flatAnchor N t 0
      let H := flatColumn N t 0
      let D := fun ω => flatAnchor N t (-1) ω - F ω
      (∀ᵐ ω ∂P, H ω = 2 * F ω + 2 * max (D ω) 0) ∧
      (MemLp F 2 P → MemLp D 2 P →
        MemLp H 2 P ∧ |√(variance H P) - 2 * √(variance F P)| ≤ 2 * √(∫ ω, D ω ^ 2 ∂P))

/-- **P:sh-order.** The same constants serve the anchor and the column at zero. -/
def SquareOrder : Prop :=
  ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ t →
        OrderAt P (flatAnchor N t 0) c C t ∧ OrderAt P (flatColumn N t 0) c C t

/-- Unit W10. The order of the anchors is a hypothesis, supplied by W9, and the step by Q9. -/
def ColumnReturn : Prop :=
  ColumnDeviation.{u} ∧ (AnchorOrder.{u} → AnchorStep.{u} → SquareOrder.{u})

end TetrominoDeposition.Sh
