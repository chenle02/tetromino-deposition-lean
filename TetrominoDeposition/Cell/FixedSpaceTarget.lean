/-
Le Chen. T:fixed-space, statement only: the flat height at two sites, at every distance d ≥ 1
and every physical time t > 0, at fixed fraction 0 < α ≤ 1. Book, Chapter 1, with Chapter 15
for the notation.
-/
module

public import TetrominoDeposition.Cell.FlatTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- **T:fixed-space, statement only.** Fix 0 < α ≤ 1, a flat solution H and t > 0. Here
X m = H_t(0) - H_t(m), A m = E (X m)²/2, U m a = E (X m - a)₊, and T p is the power p/(p+2) of
E (1 + |X d|)^(p+2). The order p ≥ 0 and the exponent q ≥ 1 are real. The constants depend on α,
and on p or q, and come before the space, the time and the distance. The first clause (all moments
are finite) is the book's remark before the proof; it gives every integral here its meaning. -/
def FixedSpace : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∃ (C K : ℝ → ℝ) (C₀ : ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (M : S → Bits), MarkedClocks α P N M →
        ∀ H : S → ℤ → ℝ≥0 → ℕ, FlatSolution P N M H →
          ∀ t : ℝ≥0, 0 < t → ∀ d : ℕ, 1 ≤ d →
            let X := fun (m : ℕ) (ω : S) => (H ω 0 t : ℝ) - (H ω m t : ℝ)
            let A := fun m : ℕ => (∫ ω, X m ω ^ 2 ∂P) / 2
            let U := fun (m : ℕ) (a : ℤ) => ∫ ω, max (X m ω - a) 0 ∂P
            let T := fun p : ℝ => (∫ ω, (1 + |X d ω|) ^ (p + 2) ∂P) ^ (p / (p + 2))
            (∀ (m : ℕ) (q : ℝ≥0), MemLp (X m) q P) ∧
            (∀ p : ℝ, 0 ≤ p →
              let g := fun a : ℤ => (1 + |(a : ℝ)|) ^ p * (U (d + 1) a - U d a)
              Summable g ∧ ∑' a, g a ≤ C p * T p) ∧
            (0 ≤ A (d + 1) - A d ∧ A (d + 1) - A d ≤ C₀) ∧
            ∀ q : ℝ, 1 ≤ q → (∫ ω, |X d ω| ^ q ∂P) ^ (1 / q) ≤ K q * √d

end TetrominoDeposition.Cell
