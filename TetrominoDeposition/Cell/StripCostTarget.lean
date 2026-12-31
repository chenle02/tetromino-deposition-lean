/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

/-- One division. U is the common event, F the parent flags and E the
visits. The last moment input is the finite strip square estimate after
weighting by the flag and integrating over the parent exterior. -/
def StripCost.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p n K : ℕ) (A S C π : ℝ), 1 ≤ A → 0 < S → 1 ≤ C → 0 ≤ π →
    ∀ (U : Set Ω) (F : Fin p → Set Ω) (E : Fin p → Fin n → ℤ → Set Ω)
      (D : Fin p → Fin n → ℤ → Ω → ℝ),
      let B := A^2*S
      let H := fun a i => U ∩ F a ∩ stripHit K (E a i) (stripMark (D a) A S i)
      let e := fun a i ω => ∑ k ∈ shifts K, D a i k ω ^ 2
      let V := fun a i k => (E a i k).indicator
        (fun ω => (F a).indicator (fun _ => (1:ℝ)) ω * |D a i k ω|)
      NullMeasurableSet U P →
      (∀ a, NullMeasurableSet (F a) P ∧ ∀ i,
        (∀ k ∈ shifts K, NullMeasurableSet (E a i k) P ∧ Integrable (D a i k) P) ∧
        NullMeasurableSet (H a i) P ∧
        IntegrableOn (fun ω => e a i ω ^ 2) (F a) P ∧
        (∫ ω in F a, e a i ω ^ 2 ∂P) ≤ 96*C*π*B^4) →
      (∑ a, ∑ i, ∑ k ∈ shifts K, P.real (U ∩ F a ∩ E a i k)) ≤ C^2*π*A*p*n →
      (∑ a, ∑ i, P.real (H a i)) ≤ (C^2+2*C)*π*p*n*A^(-(65:ℝ)) →
      2*B * (∫ ω in U, ∑ a, ∑ i, ∑ k ∈ shifts K, V a i k ω ∂P) ≤
        200*C^2*A^(-(10:ℝ))*S^2*π*p*n

end TetrominoDeposition.Cell
