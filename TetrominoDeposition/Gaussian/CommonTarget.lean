/-
Le Chen. The Gaussian comparison with common constants. T:mix-order, Book, Chapter 19,
L:mix-maxima and L:mix-a26. The estimates of Cell/GaussianTarget with their constants as
arguments. Statement only.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksTarget
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

universe u

/-- `ProfileInput` with its two constants: a pinned centred profile, the same law
after a translation, the first moment at least c √n and fourth moments at most C n². -/
def ProfileBounds (μ : Law) (c C : ℝ) : Prop :=
  (∀ᵐ (X : Profile ℝ) ∂μ, X 0 = 0) ∧
  (∀ i, Integrable (fun (X : Profile ℝ) => X i) μ ∧ (∫ X : Profile ℝ, X i ∂μ) = 0) ∧
  (∀ j : ℤ, μ.map (fun (X : Profile ℝ) i => X (j+i) - X j) = μ) ∧
  ∀ n : ℕ, 1 ≤ n →
    c * Real.sqrt n ≤ (∫ X : Profile ℝ, |X n| ∂μ) ∧
    ∀ j : ℤ, Integrable (fun X => oscillation n j X ^ 4) μ ∧
      (∫ X, oscillation n j X ^ 4 ∂μ) ≤ C * (n:ℝ)^2

/-- `Mixed` with its constant. -/
def MixedBound (μ : Law) (δ C : ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ Finset.Icc (-(n:ℤ)) 0 →
    ∀ f : ℤ → ℝ, Integrable (fun (X : Profile ℝ) => X k * offered I hI f X) μ ∧
      |∫ X : Profile ℝ, X k * offered I hI f X ∂μ| ≤ C * (n:ℝ) ^ (1-δ)

/-- The estimate in `StepVariance` with its constant. -/
def StepBound (μ : Law) (δ : ℝ) (D : ℝ≥0) (C : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → Integrable (fun (X : Profile ℝ) => X l ^ 2) μ ∧
    |(∫ X : Profile ℝ, X l ^ 2 ∂μ) / l - (D:ℝ)| ≤ C * (l:ℝ) ^ (-δ)

/-- `Squares` at one β, with its constant and first length. -/
def SquaresBound (μ : Law) (D : ℝ≥0) (β C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n →
    let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
    let h := (l:ℝ) / n
    let m := ⌈h ^ (-(1:ℝ)/2)⌉₊
    1 ≤ l ∧ 1 ≤ m ∧ ∀ x : ℤ, Integrable (squareError D l m x) μ ∧
      (∫ X, squareError D l m x X ∂μ) ≤ C * (m:ℝ) ^ (-(1:ℝ)/28)

/-- `Cell.SquareBlocks` at one power p, with its constant and first number of blocks. -/
def BlocksBound (μ : Law) (p : ℕ) (C : ℝ) (m₀ : ℕ) : Prop :=
  ∀ m : ℕ, m₀ ≤ m → ∀ l : ℕ, 1 ≤ l → l ≤ m ^ p → ∀ x : ℤ,
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (Z Y : ℕ → Ω → ℝ),
      HasLaw (fun ω j => Z j ω) (μ.map fun X j => increment l x j X) Q ∧
      (∀ j, AEMeasurable (Y j) Q) ∧
      (∀ j, MemLp (fun ω => Z j ω ^ 2 - Y j ω ^ 2) 2 Q ∧
        (∫ ω, (Z j ω ^ 2 - Y j ω ^ 2) ^ 2 ∂Q) ≤ C * (m:ℝ) ^ (-(1:ℝ)/28)) ∧
      (∀ j, Integrable (fun ω => Y j ω ^ 4) Q ∧ (∫ ω, Y j ω ^ 4 ∂Q) ≤ C) ∧
      ∀ i j : ℕ, 3 + Real.sqrt m / 4 < |(i:ℝ) - j| → IndepFun (Y i) (Y j) Q

/-- The variance per step lies between two positive bounds chosen before the law. The
upper bound uses C alone, the lower bound c alone and the error δ and K alone. -/
def CommonVariance : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ c C K : ℝ, 0 < c → 0 < C → 0 < K →
    ∃ (lo hi : ℝ≥0) (V : ℝ), 0 < lo ∧ lo ≤ hi ∧ 0 < V ∧
      ∀ (μ : Law) [IsProbabilityMeasure μ], ProfileBounds μ c C → MixedBound μ δ K →
        ∃ D : ℝ≥0, lo ≤ D ∧ D ≤ hi ∧ StepBound μ δ D V

/-- Averages of squares. The power p of the list is chosen from β, the constant and the
first length from the constants of the inputs, and all of them before the law and D. -/
def CommonSquares : Prop :=
  ∀ δ β : ℝ, 0 < β → β < min (δ/4) (1/4) → ∃ p : ℕ,
    ∀ (V C : ℝ) (m₀ : ℕ), 0 < V → 0 < C → ∃ (S : ℝ) (n₀ : ℕ), 0 < S ∧
      ∀ (μ : Law) [IsProbabilityMeasure μ] (D : ℝ≥0) (c₁ C₁ : ℝ), ProfileBounds μ c₁ C₁ →
        StepBound μ δ D V → BlocksBound.{u} μ p C m₀ → SquaresBound μ D β S n₀

/-- Expected maxima against the walk of the same variance per step. The exponent a depends
on δ alone. The constant and the first length precede the law, its variance D ≤ hi,
the walk and the offers. The average of squares is used at β = δ/8 only. -/
def CommonComparison : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∃ a : ℝ, 0 < a ∧
    ∀ (c C K S : ℝ) (n₁ : ℕ) (hi : ℝ≥0), 0 < c → 0 < C → 0 < K → 0 < S →
    ∃ (A : ℝ) (n₀ : ℕ), 0 < A ∧ 1 ≤ n₀ ∧
      ∀ (μ : Law) [IsProbabilityMeasure μ] (D : ℝ≥0), 0 < D → D ≤ hi →
      ProfileBounds μ c C → MixedBound μ δ K → SquaresBound μ D (δ/8) S n₁ →
      ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
      ∀ n : ℕ, n₀ ≤ n → ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius n →
      ∀ f : ℤ → ℝ, Integrable (offered I hI f) μ ∧ Integrable (offered I hI f) ν ∧
        |(∫ X, offered I hI f X ∂μ) - (∫ X, offered I hI f X ∂ν)| ≤
          A * Real.sqrt n * (n:ℝ) ^ (-a)

/-- The part of the comparison that mentions neither the clocks nor the fraction. -/
def CommonGaussian : Prop :=
  CommonVariance ∧ CommonSquares.{u} ∧ CommonComparison

end TetrominoDeposition.Gaussian
