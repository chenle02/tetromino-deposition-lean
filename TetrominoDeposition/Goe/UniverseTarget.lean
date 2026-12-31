/-
Le Chen. T:goe-flat and C:goe-variance on sample spaces in Type u.
The variance law is the statement of VarianceFromReferenceTarget with
the clock space and the three parameter predicates in the same universe.
-/
module

public import TetrominoDeposition.Goe.FlatTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

universe u

/-- The variance limit at every fixed positive fraction for one law ρ of the unscaled
variable. The height at each time and the identity under ρ are square integrable. -/
def VarianceLawAt (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
    Mix.PhysicalSpeed.{u} α v → StepVarianceAt.{u} α D → ResponseAt.{u} α D Λ →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Graphical.Counts) (B : S → Cell.Bits), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H →
      let L := (Λ * (D : ℝ) ^ 2 / 8) ^ (2 / 3 : ℝ) * variance id ρ
      MemLp id 2 ρ ∧ (∀ t : ℝ≥0, MemLp (fun ω => (H ω 0 t : ℝ)) 2 P) ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ (-(2 / 3) : ℝ) * variance (fun ω => (H ω 0 t : ℝ)) P)
        atTop (𝓝 L) ∧
      L = flatScale D Λ ^ 2 * (4 : ℝ) ^ (-(2 / 3) : ℝ) * variance id ρ ∧ 0 < L

/-- A single GOE law gives both limits at every positive fraction. -/
def FlatLawAndVarianceTarget : Prop :=
  ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
    IsGoeLaw ρ ∧ FlatLaw.{u} ρ ∧ VarianceLawAt.{u} ρ

end TetrominoDeposition.Goe
