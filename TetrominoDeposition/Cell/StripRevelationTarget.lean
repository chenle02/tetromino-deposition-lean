/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MovingRowsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- A test using just the rows in S. -/
def seesRows (S : Set ℤ) (X : Counts × Marks → ℝ) : Prop :=
  ∀ x y, X (takeRows S x y) = X x

def rowMean (μ : Measure (Counts × Marks)) (S : Set ℤ)
    (X : Counts × Marks → ℝ) (x : Counts × Marks) :=
  ∫ y, X (takeRows S x y) ∂μ

def throughStrip (W : ℕ) (i : ℤ) : Set ℤ := Iio ((i+1)*(W:ℤ))

def inStrip (W : ℕ) (i : ℤ) : Set ℤ := Ico (i*(W:ℤ)) ((i+1)*(W:ℤ))

def stripDiff (μ : Measure (Counts × Marks)) (W : ℕ)
    (X : Counts × Marks → ℝ) (i : ℤ) (x : Counts × Marks) :=
  rowMean μ (throughStrip W i) X x - rowMean μ (throughStrip W (i-1)) X x

end Chord

open Chord

/-- Work in moving coordinates at fixed exterior, with a bounded
function of the child clock. Its mean is subtracted in the limit. -/
def StripRevelation.{v} : Prop :=
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M →
    let μ := P.map fun ω => (N ω,marks (M ω))
    ∀ (W : ℕ) (B : ℝ) (X : Counts × Marks → ℝ),
      0 < W → 0 ≤ B → Measurable X → (∀ᵐ x ∂μ, |X x| ≤ 2*B) →
      let D := stripDiff μ W X
      (∀ S : Set ℤ,
        Measurable (rowMean μ S X) ∧ seesRows S (rowMean μ S X) ∧
        (∀ᵐ x ∂μ, |rowMean μ S X x| ≤ 2*B) ∧
        ∀ Y : Counts × Marks → ℝ, Measurable Y → Integrable Y μ → seesRows S Y →
          pairing μ Y (rowMean μ S X) = pairing μ Y X) ∧
      (∀ i, Measurable (D i) ∧ seesRows (throughStrip W i) (D i) ∧
        (∀ᵐ x ∂μ, |D i x| ≤ 4*B) ∧
        (∀ᵐ x ∂μ, rowMean μ (inStrip W i)ᶜ (D i) x = 0) ∧
        ∀ Y : Counts × Marks → ℝ, Measurable Y → Integrable Y μ →
          seesRows (inStrip W i)ᶜ Y → pairing μ Y (D i) = 0) ∧
      (∀ i j, i ≠ j → pairing μ (D i) (D j) = 0) ∧
      Tendsto (fun n : ℕ => ∫ x,
        ((∑ i ∈ shifts n, D i x) - (X x - ∫ y, X y ∂μ))^2 ∂μ)
        atTop (nhds 0)

end TetrominoDeposition.Cell
