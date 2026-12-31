/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRevelationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Use the inverse translation by j strips, as in averageSlide. -/
def stripAverage (W L : ℕ) (Z : Counts × Marks → ℝ) (x : Counts × Marks) :=
  (∑ j ∈ shifts L, Z (moveRows (-(j*(W:ℤ))) x)) / ((shifts L).card:ℝ)

def stripEnergy (D : ℤ → Counts × Marks → ℝ) (x : Counts × Marks) :=
  ∑' i : ℤ, D i x ^ 2

end Chord

open Chord

/-- All three square bounds at a fixed parent exterior for any
measurable section Z bounded by 2B almost surely. -/
def StripSquares.{v} : Prop :=
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M →
    let μ := P.map fun ω => (N ω,marks (M ω))
    ∀ (W L : ℕ) (B : ℝ) (Z : Counts × Marks → ℝ),
      0 < W → 0 ≤ B → Measurable Z → (∀ᵐ x ∂μ, |Z x| ≤ 2*B) →
      let V := stripAverage W L Z
      let D := stripDiff μ W V
      let A := stripDiff μ W Z
      Measurable V ∧ (∀ᵐ x ∂μ, |V x| ≤ 2*B) ∧
      (∫ x, V x ∂μ) = (∫ x, Z x ∂μ) ∧
      (∫ x, V x^2 ∂μ) ≤ (∫ x, Z x^2 ∂μ) ∧
      (∀ i : ℤ, ∀ᵐ x ∂μ,
        D i x = (∑ j ∈ shifts L, A (i-j) (moveRows (-(j*(W:ℤ))) x)) /
          ((shifts L).card:ℝ)) ∧
      (∀ i : ℤ, (∀ᵐ x ∂μ, |D i x| ≤ 4*B) ∧
        (∫ x, D i x ^ 2 ∂μ) ≤ 4*B^2 / (2*(L:ℝ)+1)) ∧
      (∀ J : Finset ℤ, (∑ i ∈ J, ∫ x, D i x ^ 2 ∂μ) ≤ (∫ x, V x^2 ∂μ) ∧
        (∫ x, (∑ i ∈ J, D i x ^ 2)^2 ∂μ) ≤ 96*B^4) ∧
      (∀ᵐ x ∂μ, Summable (fun i : ℤ => D i x ^ 2)) ∧
      MemLp (stripEnergy D) 2 μ ∧
      (∫ x, (stripEnergy D x)^2 ∂μ) ≤ 96*B^4

end TetrominoDeposition.Cell
