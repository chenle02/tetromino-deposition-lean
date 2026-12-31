/-
Le Chen. T:fixed-scale, statement only: the variance of the flat height against the scale B of
the speed, the height difference at every distance d ≥ 1, and the exponents of the variance
and the speed. Book, Chapter 1, also for B and for X and ≐.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- **T:fixed-scale, statement only.** Fix 0 < α ≤ 1. The three clauses on v and B are those of
T:rc-scales and T:fixed-comparison. The numbers l and r are the lower and upper limits of
log κ(x) / log x as x ↓ 0, with κ = `kappa v`. All four limits are taken in the extended reals, so
each equation also says that the limit is finite. The relation f ≐ g is written out: for every
ε > 0, both quantities are positive and |log (f/g)| ≤ ε log t from a time on. These times T₀ ε and
T q ε come before the space, and T q ε serves every distance d ≥ 1. -/
def FixedScale : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∃ v B : ℝ → ℝ, CommonVelocityOn.{u} α v ∧
      (∀ t : ℝ, 0 < t → 0 < B t ∧ t * kappa v (1 / B t) = B t) ∧
      (∀ t b : ℝ, 0 < t → 0 < b → t * kappa v (1 / b) = b → b = B t) ∧
      ∃ l r : ℝ,
        liminf (fun x : ℝ => ((Real.log (kappa v x) / Real.log x : ℝ) : EReal)) (𝓝[>] 0) = l ∧
        limsup (fun x : ℝ => ((Real.log (kappa v x) / Real.log x : ℝ) : EReal)) (𝓝[>] 0) = r ∧
        1 < l ∧ l ≤ r ∧ r ≤ 3 ∧
        ∃ (T₀ : ℝ → ℝ) (T : ℝ → ℝ → ℝ),
          ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
            (N : S → Counts) (M : S → Bits), MarkedClocks α P N M →
            ∀ H : S → ℤ → ℝ≥0 → ℕ, FlatSolution P N M H →
              let V := fun t : ℝ≥0 => variance (fun ω => (H ω 0 t : ℝ)) P
              (∀ ε : ℝ, 0 < ε → ∀ t : ℝ≥0, T₀ ε ≤ (t : ℝ) →
                MemLp (fun ω => (H ω 0 t : ℝ)) 2 P ∧ 0 < V t ∧ 0 < B t ∧
                  |Real.log (V t / B t ^ 2)| ≤ ε * Real.log t) ∧
              (∀ q : ℝ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∀ t : ℝ≥0, T q ε ≤ (t : ℝ) → ∀ d : ℕ, 1 ≤ d →
                let X := fun (m : ℕ) (ω : S) => (H ω 0 t : ℝ) - (H ω m t : ℝ)
                let Y := (∫ ω, |X d ω| ^ q ∂P) ^ (1 / q)
                MemLp (X d) (ENNReal.ofReal q) P ∧ 0 < Y ∧ 0 < V t ∧
                  |Real.log (Y / √(min (d : ℝ) (V t)))| ≤ ε * Real.log t) ∧
              liminf (fun t : ℝ≥0 => ((Real.log (V t) / Real.log t : ℝ) : EReal)) atTop =
                ((2 / (1 + r) : ℝ) : EReal) ∧
              limsup (fun t : ℝ≥0 => ((Real.log (V t) / Real.log t : ℝ) : EReal)) atTop =
                ((2 / (1 + l) : ℝ) : EReal)

end TetrominoDeposition.Cell
