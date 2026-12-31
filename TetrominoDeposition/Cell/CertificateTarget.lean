/-
Le Chen. Separating disjoint certificates. Book, Chapter 16.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

/-- A missing threshold leaves a coordinate free. -/
abbrev Certificate {ι : Type} (X : ι → Type) := ∀ i, Option (X i)

variable {ι κ : Type} {X : ι → Type}

/-- In this tuple, each coordinate is used by at most one position. -/
def Separate (c : κ → Certificate X) : Prop :=
  ∀ i j k, c j i ≠ none → c k i ≠ none → j = k

/-- Increasing tests impose lower thresholds, decreasing tests upper ones. -/
def Accepts [∀ i, LinearOrder (X i)] (up : Bool) (c : Certificate X)
    (x : ∀ i, X i) : Prop :=
  ∀ i a, c i = some a → if up then a ≤ x i else x i ≤ a

/-- The choice of tuple must work simultaneously for all positions. -/
def Succeeds [∀ i, LinearOrder (X i)] (up : Bool) (A : Set (κ → Certificate X))
    (y : κ → ∀ i, X i) : Prop :=
  ∃ c ∈ A, ∀ j, Accepts up (c j) (y j)

/-- L:tt-certs, including the product estimate for possibly different
events and the power estimate for copies of the same event. -/
def CertificateComparison : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (up : Bool) (A : Set (κ → Certificate X)),
    (∀ c ∈ A, Separate c) →
    let P := Measure.pi μ
    let old := P {x | Succeeds up A (fun _ => x)}
    old ≤ (Measure.pi (fun _ : κ => P)) {y | Succeeds up A y} ∧
    (∀ F : κ → Set (∀ i, X i),
      (∀ c ∈ A, ∀ j x, Accepts up (c j) x → x ∈ F j) → old ≤ ∏ j, P (F j)) ∧
    (∀ F : Set (∀ i, X i),
      (∀ c ∈ A, ∀ j x, Accepts up (c j) x → x ∈ F) → old ≤ P F ^ Fintype.card κ)

end TetrominoDeposition.Cell
