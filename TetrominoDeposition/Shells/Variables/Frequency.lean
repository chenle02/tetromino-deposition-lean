/-
Le Chen. The probability and locality clauses. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Bands

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)

/-- Exactly the integer exponents in [d log₂ n, e log₂ n]. -/
def indices (d e n : ℝ) : Finset ℕ :=
  Finset.Ico ⌈d * Real.log n / Real.log 2⌉₊ (⌊e * Real.log n / Real.log 2⌋₊ + 1)

open scoped Classical in
def excess (U : Readers) (ρ Z D d e n ε : ℝ) : Set Copies :=
  let R := indices d e n
  {z | ε * (R.card : ℝ) < ((R.filter fun j => z ∉ good U ρ Z D j).card : ℝ)}

/-- The cut law is the product law M of two independent whole axes.
All identities on records are pointwise. The individual inequalities,
their inner and outer intersections and the full intersection are
measurable, also after composition with any measurable cut reader. -/
structure LocalTests (B : ℝ → ℝ) (M : Measure Copies) (U : Readers) : Prop where
  measurable : ∀ D, 1 ≤ D → ∀ I j, Measurable (U D I j)
  read : ∀ D, 1 ≤ D → ∀ I j, Measurable (value U D I j)
  lower : ∀ D, 1 ≤ D → ∀ I j z, 1 ≤ value U D I j z
  increasing : ∀ D, 1 ≤ D → ∀ I z, Monotone (fun j => value U D I j z)
  invariant : ∀ D, 1 ≤ D → ∀ I j l, l ≤ j → ∀ z,
    value U D I j (Cell.exchangeAt (cylinder B D l) z) = value U D I j z
  independent : ∀ D, 1 ≤ D → iIndepFun (fun I z j => value U D I j z) M
  split : ∀ D, 1 ≤ D → ∀ ρ Z h j,
    (∀ I, MeasurableSet (test U ρ Z D I j)) ∧
    MeasurableSet (inside U ρ Z D h j) ∧ MeasurableSet (outside U ρ Z D h j) ∧
    MeasurableSet (good U ρ Z D j) ∧
    good U ρ Z D j = inside U ρ Z D h j ∩ outside U ρ Z D h j

/-- Strict exceedance of the supremum, expressed by a union so an
unbounded sequence cannot turn into zero by the real sSup convention. -/
def Exponential (M : Measure Copies) (U : Readers) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ D, 1 ≤ D → ∀ I y, 1 ≤ y →
    M.real {z | ∃ j, y < value U D I j z} ≤ C * Real.exp (-c*y)

def Rare (M : Measure Copies) (U : Readers) (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ D, 1 ≤ D → ∀ Z, 1 ≤ Z → ∀ I,
    M.real {z | ∃ j, radius k * span I ≤ radius j ∧ z ∉ test U ρ Z D I j} ≤ ε

/-- No exceptional fraction, decay power or size is fixed when choosing U. -/
def Frequency (M : Measure Copies) (U : Readers) (ρ d e : ℝ) : Prop :=
  ∀ ε J : ℝ, 0 < ε → 0 < J →
    ∃ Z₀ C : ℝ, 1 ≤ Z₀ ∧ 0 < C ∧
      ∀ᶠ n : ℝ in atTop, ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D →
        MeasurableSet (excess U ρ Z D d e n ε) ∧
        M.real (excess U ρ Z D d e n ε) ≤ C * n ^ (-J)

end TetrominoDeposition.Shells.Variables
