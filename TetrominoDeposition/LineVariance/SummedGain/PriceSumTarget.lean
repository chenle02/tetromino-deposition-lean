/-
Le Chen. T:line-variance. Abstract price summation in L:jar-price, Chapter 13. Statement
only.
-/
module

public import TetrominoDeposition.Cell.LatticeKernel

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.LineVariance.SummedGain

open Cell.Competition (remainderAt)

/-- The deterministic identity at every integer x, including 0 and −1. -/
def IntegerPriceSum : Prop :=
  ∀ x : ℤ, (∀ a : ℤ, 0 ≤ remainderAt a x) ∧
    HasSum (fun a : ℤ => remainderAt a x) ((x : ℝ) * (x + 1) / 2)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The properties of a height difference needed for the expectation.
Measurability is explicit so the price level sets are measurable. -/
structure Difference (P : Measure Ω) (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  integer : ∀ᵐ ω ∂P, ∃ z : ℤ, X ω = z
  square : MemLp X 2 P
  centered : (∫ ω, X ω ∂P) = 0

/-- U at the integer price a. -/
def price (P : Measure Ω) (X : Ω → ℝ) (a : ℤ) : ℝ :=
  ∫ ω, max (X ω - (a : ℝ)) 0 ∂P

/-- A for the height difference X. -/
def halfSquare (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω ^ 2 ∂P) / 2

/-- X is the difference at separation d, Y at d+1. The event E, including
the common ancestor and good lists, and the factor c are fixed before a. -/
structure PriceSum.{u} : Prop where
  integer : IntegerPriceSum
  average : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ), Difference P X →
    HasSum (fun a : ℤ => price P X a - max (-(a : ℝ)) 0) (halfSquare P X)
  increment : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ), Difference P X → Difference P Y →
    HasSum (fun a : ℤ => price P Y a - price P X a) (halfSquare P Y - halfSquare P X)
  partition : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ), Difference P X → ∀ E : Set Ω,
    HasSum (fun a : ℤ => P.real {ω | X ω = (a : ℝ) ∧ ω ∈ E}) (P.real E)
  gain : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ), Difference P X → Difference P Y → ∀ (E : Set Ω) (c : ℝ),
    (∀ a : ℤ, c * P.real {ω | X ω = (a : ℝ) ∧ ω ∈ E} ≤ price P Y a - price P X a) →
    c * P.real E ≤ halfSquare P Y - halfSquare P X

end TetrominoDeposition.LineVariance.SummedGain
