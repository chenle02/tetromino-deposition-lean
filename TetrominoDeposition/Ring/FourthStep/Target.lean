/-
Le Chen. A fourth-moment bound for successive real differences. Book, Chapter 17.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

/-- Only the cubic mixed moment must vanish. In the iteration the
conditions concern just the first n terms, and the prefix starts at 0. -/
def FourthStep.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    (∀ S Y : Ω → ℝ, MemLp S 4 P → MemLp Y 4 P →
      (∫ ω, (S ω)^3 * Y ω ∂P) = 0 →
      MemLp (S + Y) 4 P ∧
      lpNorm (S + Y) 4 P ^ 2 ≤ lpNorm S 4 P ^ 2 + 4 * lpNorm Y 4 P ^ 2) ∧
    ∀ (n : ℕ) (Y : ℕ → Ω → ℝ),
      let S := fun i => ∑ j ∈ Finset.range i, Y j
      (∀ i < n, MemLp (Y i) 4 P) →
      (∀ i < n, (∫ ω, (S i ω)^3 * Y i ω ∂P) = 0) →
      MemLp (S n) 4 P ∧
      lpNorm (S n) 4 P ^ 2 ≤ 4 * ∑ i ∈ Finset.range n, lpNorm (Y i) 4 P ^ 2

end TetrominoDeposition.Ring
