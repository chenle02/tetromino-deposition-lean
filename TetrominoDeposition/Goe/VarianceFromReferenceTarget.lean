/-
Le Chen. C:goe-variance, statement only. Book, Chapters 1 and 18.
-/
module

public import TetrominoDeposition.Goe.ReferenceTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

/-- The variance limit at every fixed positive fraction for one law ρ of the unscaled
variable. The height at each time and the identity under ρ are square integrable. -/
def VarianceLaw (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
    Mix.PhysicalSpeed.{0} α v → StepVarianceAt.{0} α D → ResponseAt.{0} α D Λ →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Graphical.Counts) (B : S → Cell.Bits), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H →
      let L := (Λ * (D : ℝ) ^ 2 / 8) ^ (2 / 3 : ℝ) * variance id ρ
      MemLp id 2 ρ ∧ (∀ t : ℝ≥0, MemLp (fun ω => (H ω 0 t : ℝ)) 2 P) ∧
      Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ (-(2 / 3) : ℝ) * variance (fun ω => (H ω 0 t : ℝ)) P)
        atTop (𝓝 L) ∧
      L = flatScale D Λ ^ 2 * (4 : ℝ) ^ (-(2 / 3) : ℝ) * variance id ρ ∧ 0 < L

/-- **C:goe-variance.** Given the conditional T:goe-flat and its hypothesis,
one GOE probability law serves both the distributional limit and the variance limit. -/
def VarianceFromReference : Prop :=
  FlatFromReference.{0} → ReferenceInput →
    ∃ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ),
      IsGoeLaw ρ ∧ FlatLaw.{0} ρ ∧ VarianceLaw ρ

end TetrominoDeposition.Goe
