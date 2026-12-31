/-
Le Chen. The count of nested sequences of centres, with no model. Book, Chapter
16. A lemma of the proof of P:tt-many, not a statement.
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange

/-- Tests at scales j and centres a. `first j a` is the book's D_a and
`child j a j' a'` is D_{aa'}, zero when a' is not nested in a. `Out j a g` says
that g reads only the clocks outside the box of a at the scale j. -/
structure Nested {Ω A : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (D : Finset ℕ) (d : ℕ)
    (c q : ℝ) (centres : ℕ → Finset A) (first : ℕ → A → Ω → ℝ≥0∞)
    (child : ℕ → A → ℕ → A → Ω → ℝ≥0∞) (Out : ℕ → A → (Ω → ℝ≥0∞) → Prop) : Prop where
  first_meas : ∀ j a, Measurable (first j a)
  child_meas : ∀ j a j' a', Measurable (child j a j' a')
  first_out : ∀ j ∈ D, ∀ a ∈ centres j, Out j a (first j a)
  child_out : ∀ j ∈ D, ∀ j' ∈ D, j' + d ≤ j → ∀ a ∈ centres j, ∀ a' ∈ centres j', ∀ g,
    Measurable g → Out j a g → Out j' a' (g * child j a j' a')
  first_sum : ∀ j ∈ D, ∑ a ∈ centres j, ∫⁻ ω, first j a ω ∂μ ≤ ENNReal.ofReal c
  child_sum : ∀ j ∈ D, ∀ j' ∈ D, j' + d ≤ j → ∀ a ∈ centres j, ∀ g, Measurable g →
    Out j a g → ∑ a' ∈ centres j', ∫⁻ ω, g ω * child j a j' a' ω ∂μ ≤
      ENNReal.ofReal q * ∫⁻ ω, g ω ∂μ

/-- At ω the scales of B have centres which pass all tests: the first one at every
scale, and the child one at every two scales at distance at least d. -/
def Seen {Ω A : Type*} (d : ℕ) (centres : ℕ → Finset A) (first : ℕ → A → Ω → ℝ≥0∞)
    (child : ℕ → A → ℕ → A → Ω → ℝ≥0∞) (B : Finset ℕ) (ω : Ω) : Prop :=
  ∃ a : ℕ → A, ∀ j ∈ B, a j ∈ centres j ∧ 1 ≤ first j (a j) ω ∧
    ∀ j' ∈ B, j' + d ≤ j → 1 ≤ child j (a j) j' (a j') ω

/-- Off a set of this measure, no more than a fraction ε of the scales of an
interval D is seen. The set need not be measurable. -/
def NestedCount.{u,w} : Prop :=
  ∀ (Ω : Type u) (A : Type w) [MeasurableSpace Ω] (μ : Measure Ω) (m M d : ℕ) (c q ε : ℝ)
    (centres : ℕ → Finset A) (first : ℕ → A → Ω → ℝ≥0∞)
    (child : ℕ → A → ℕ → A → Ω → ℝ≥0∞) (Out : ℕ → A → (Ω → ℝ≥0∞) → Prop),
    0 < d → 0 ≤ c → 0 < q → q ≤ 1 → 0 < ε →
    let D := Finset.Ico m M
    Nested μ D d c q centres first child Out →
      μ {ω | ∃ B ⊆ D, ε * (D.card : ℝ) < (B.card : ℝ) ∧ Seen d centres first child B ω} ≤
        ENNReal.ofReal (2 * d * c * q⁻¹ * (2 * q ^ ε) ^ ((D.card : ℝ) / d))

end TetrominoDeposition.Exchange
