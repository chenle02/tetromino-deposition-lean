/-
Le Chen. Conditional comparison of maxima on the integer line. Book, Chapter 16. The book
follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Graphical.Target
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

abbrev Law := Measure (Profile ℝ)

def offered (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ) (X : Profile ℝ) : ℝ :=
  I.sup' hI fun i => X i + f i

def radius (n : ℕ) := Finset.Icc (-(n:ℤ)) n

def oscillation (n : ℕ) (j : ℤ) (X : Profile ℝ) : ℝ :=
  (radius n).sup' (show (radius n).Nonempty from
    ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩) fun i => |X (j+i) - X j|

/-- Translation of the entire pinned profile and fourth moment bounds.
All expectations below are real expectations. -/
def ProfileInput (μ : Law) : Prop :=
  (∀ᵐ (X : Profile ℝ) ∂μ, X 0 = 0) ∧
  (∀ i, Integrable (fun (X : Profile ℝ) => X i) μ ∧ (∫ X : Profile ℝ, X i ∂μ) = 0) ∧
  (∀ j : ℤ, μ.map (fun (X : Profile ℝ) i => X (j+i) - X j) = μ) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    c * Real.sqrt n ≤ (∫ X : Profile ℝ, |X n| ∂μ) ∧
    ∀ j : ℤ, Integrable (fun X => oscillation n j X ^ 4) μ ∧
      (∫ X, oscillation n j X ^ 4 ∂μ) ≤ C * (n:ℝ)^2

/-- Arbitrary deterministic offers, including offers at the origin. -/
def Mixed (μ : Law) (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ Finset.Icc (-(n:ℤ)) 0 →
    ∀ f : ℤ → ℝ, Integrable (fun (X : Profile ℝ) => X k * offered I hI f X) μ ∧
      |∫ X : Profile ℝ, X k * offered I hI f X ∂μ| ≤ C * (n:ℝ) ^ (1-δ)

/-- A single variance works at every length. -/
def StepVariance (μ : Law) (δ : ℝ) (D : ℝ≥0) : Prop :=
  0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 1 ≤ l →
    Integrable (fun (X : Profile ℝ) => X l ^ 2) μ ∧
    |(∫ X : Profile ℝ, X l ^ 2 ∂μ) / l - (D:ℝ)| ≤ C * (l:ℝ) ^ (-δ)

def increment (l : ℕ) (x : ℤ) (j : ℕ) (X : Profile ℝ) :=
  (X (x + (j:ℤ)*l + l) - X (x + (j:ℤ)*l)) / Real.sqrt l

def squareError (D : ℝ≥0) (l m : ℕ) (x : ℤ) (X : Profile ℝ) : ℝ :=
  ((∑ j ∈ Finset.range m, increment l x j X ^ 2) / (m:ℝ) - D)^2

/-- The estimate supplied separately by time evolution and localization. -/
def Squares (μ : Law) (δ : ℝ) (D : ℝ≥0) : Prop :=
  ∀ β : ℝ, 0 < β → β < min (δ/4) (1/4) →
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      let l := ⌊(n:ℝ) ^ (1-β) + 1/2⌋₊
      let h := (l:ℝ) / n
      let m := ⌈h ^ (-(1:ℝ)/2)⌉₊
      1 ≤ l ∧ 1 ≤ m ∧ ∀ x : ℤ, Integrable (squareError D l m x) μ ∧
        (∫ X, squareError D l m x X ∂μ) ≤ C * (m:ℝ) ^ (-(1:ℝ)/28)

/-- D is the variance of each unit increment. -/
def Walk (ν : Law) (D : ℝ≥0) : Prop :=
  (∀ᵐ (X : Profile ℝ) ∂ν, X 0 = 0) ∧
  iIndepFun (fun (i : ℤ) (X : Profile ℝ) => X (i+1) - X i) ν ∧
  ∀ i : ℤ, HasLaw (fun (X : Profile ℝ) => X (i+1) - X i) (gaussianReal 0 D) ν

def WalkExists : Prop :=
  ∀ D : ℝ≥0, 0 < D → ∃ ν : Law, IsProbabilityMeasure ν ∧ Walk ν D

/-- Conditional on spatial estimates, without the squares hypothesis. -/
def ConditionalStepVariance : Prop :=
  ∀ (μ : Law) [IsProbabilityMeasure μ] (δ : ℝ), 0 < δ → δ ≤ 1/2 →
    ProfileInput μ → Mixed μ δ → ∃ D : ℝ≥0, StepVariance μ δ D

/-- Conditional on the profile estimates and the dynamics estimate for
squares. The line writer supplies the subsequent conversion to B and W. -/
def ConditionalReplacement : Prop :=
  ∀ (μ : Law) [IsProbabilityMeasure μ] (δ : ℝ) (D : ℝ≥0), 0 < δ → δ ≤ 1/2 →
    ProfileInput μ → Mixed μ δ → StepVariance μ δ D → Squares μ δ D →
    ∃ (a C : ℝ) (n₀ : ℕ), 0 < a ∧ 0 < C ∧ 1 ≤ n₀ ∧
      ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
      ∀ n : ℕ, n₀ ≤ n → ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius n →
      ∀ f : ℤ → ℝ, Integrable (offered I hI f) μ ∧ Integrable (offered I hI f) ν ∧
        |(∫ X, offered I hI f X ∂μ) - (∫ X, offered I hI f X ∂ν)| ≤
          C * Real.sqrt n * (n:ℝ) ^ (-a)

end TetrominoDeposition.Gaussian
