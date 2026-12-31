/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRevelationTarget
public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

/-- Keep the rows of S and independently replace its complement. For
strip i take S = (inStrip W i)ᶜ. The level equivalence specifies the
lower median, including when the law has atoms. -/
def StripMedian.{v} : Prop :=
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M →
    let μ := P.map fun ω => (N ω,marks (M ω))
    ∀ (S : Set ℤ) (G : Counts × Marks → ℝ), Measurable G → MemLp G 2 μ →
      let F := fun x y => G (takeRows S x y)
      ∃ m : Counts × Marks → ℝ, Measurable m ∧ seesRows S m ∧
        (∀ x, isMedian μ (F x) (m x) ∧
          ∀ r : ℝ, m x ≤ r ↔ 1/2 ≤ μ.real {y | F x y ≤ r}) ∧
        (∀ᵐ x ∂μ, (m x)^2 ≤ 2 * rowMean μ S (fun y => (G y)^2) x) ∧
        MemLp m 2 μ ∧
        ∀ B : ℝ, 0 ≤ B →
          let L := fun x => max (|G x - m x| - B) 0
          let H := fun p : (Counts × Marks) × (Counts × Marks) =>
            max (|G p.1 - F p.1 p.2| - B) 0
          Integrable L μ ∧ Integrable H (μ.prod μ) ∧
          (∀ᵐ x ∂μ, L x ≤ 2 * ∫ y, H (x,y) ∂μ) ∧
          (∫ x, L x ∂μ) ≤ 2 * ∫ p, H p ∂μ.prod μ

end TetrominoDeposition.Cell
