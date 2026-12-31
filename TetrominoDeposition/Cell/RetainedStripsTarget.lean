/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripSquaresTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- Rows of strips −K through K, including both end strips. -/
def retainedRows (W K : ℕ) : Set ℤ :=
  Ico (-(K:ℤ)*(W:ℤ)) (((K:ℤ)+1)*(W:ℤ))

end Chord

open Chord

/-- At fixed exterior, V is the centred child and G can include the
parent indicator. The estimate uses the actual change of G when only
the exterior strips are replaced. The clock application is separate. -/
def RetainedStrips.{v} : Prop :=
  (∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M →
    let μ := P.map fun ω => (N ω,marks (M ω))
    ∀ (W K : ℕ) (B : ℝ) (V G : Counts × Marks → ℝ),
      0 < W → 0 ≤ B → Measurable V → (∀ᵐ x ∂μ, |V x| ≤ 2*B) →
      (∫ x, V x ∂μ) = 0 → Measurable G → MemLp G 2 μ →
      let S := retainedRows W K
      let D := stripDiff μ W V
      let H := fun x => V x - ∑ i ∈ shifts K, D i x
      let G' := fun p : (Counts × Marks) × (Counts × Marks) =>
        G (takeRows S p.1 p.2)
      let Δ := G ∘ Prod.fst - G'
      let e := pairing μ G V - ∑ i ∈ shifts K, pairing μ G (D i)
      MemLp Δ 2 (μ.prod μ) ∧ MemLp H 2 μ ∧
      (∀ i ∉ shifts K, pairing (μ.prod μ) G' (D i ∘ Prod.fst) = 0) ∧
      (∫ x, H x ^ 2 ∂μ) ≤ (∫ x, V x ^ 2 ∂μ) ∧
      e = pairing (μ.prod μ) Δ (H ∘ Prod.fst) ∧
      |e|^2 ≤ (∫ p, Δ p ^ 2 ∂μ.prod μ) * (∫ x, V x ^ 2 ∂μ)) ∧
  ∀ R m : ℕ, 1 ≤ R → m ≤ R^2 → m * (shifts (R^10)).card ≤ 3*R^12

end TetrominoDeposition.Cell
