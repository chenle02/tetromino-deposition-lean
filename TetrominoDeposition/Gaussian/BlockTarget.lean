/-
Le Chen. One full block of the comparison of smooth maxima. Book, Chapter 16. The comparison
follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- Smooth maximum of the left offers and one competitor on the right.
The left offers and the right offset are in scaled units.
The profile and the right displacement are in original units. -/
def blockOffer (n : ℕ) (τ : ℝ) (I : Finset ℤ) (f : ℤ → ℝ) (c : ℝ)
    (X : Profile ℝ) (z : ℝ) : ℝ :=
  τ * Real.log ((∑ i ∈ I, Real.exp ((X i / Real.sqrt n + f i) / τ)) +
    Real.exp ((z / Real.sqrt n + c) / τ))

/-- Conditional on the profile estimates, Mixed and Squares. The left
sites are measured from the start of the block. A single Gaussian
displacement replaces the m successive increments of length l.
The constants precede the sites and both sets of offers. -/
def ConditionalBlockReplacement : Prop :=
  ∀ (μ : Law) [IsProbabilityMeasure μ] (δ : ℝ) (D : ℝ≥0), 0 < δ → δ ≤ 1/2 → 0 < D →
    ProfileInput μ → Mixed μ δ → Squares μ δ D →
    ∀ β : ℝ, 0 < β → β < min (δ/4) (1/4) →
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
      let h := (l:ℝ) / n
      let m := ⌈h ^ (-(1:ℝ)/2)⌉₊
      let τ := (n:ℝ) ^ (-β/300)
      let ρ := gaussianReal 0 ((m:ℝ≥0) * l * D)
      ∀ (I : Finset ℤ), I.Nonempty → I ⊆ Finset.Icc (-4*(n:ℤ)) 0 →
      ∀ (f : ℤ → ℝ) (c : ℝ),
        let F := blockOffer n τ I f c
        Integrable (fun X : Profile ℝ => F X (X ((m*l:ℕ) : ℤ))) μ ∧
        Integrable (fun p : Profile ℝ × ℝ => F p.1 p.2) (μ.prod ρ) ∧
        |(∫ X : Profile ℝ, F X (X ((m*l:ℕ) : ℤ)) ∂μ) -
          (∫ p : Profile ℝ × ℝ, F p.1 p.2 ∂μ.prod ρ)| ≤
          C * (m*h) * τ

end TetrominoDeposition.Gaussian
