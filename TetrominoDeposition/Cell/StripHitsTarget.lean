/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

namespace Chord

/-- A child with a retained visit to a marked strip. Heavy parents
are charged for every child in the estimate only. -/
def stripHit {Ω : Type*} (K : ℕ) (E M : ℤ → Set Ω) : Set Ω :=
  {ω | ∃ k ∈ shifts K, ω ∈ E k ∧ ω ∈ M k}

end Chord

open Chord

/-- U is the common event and F the parent flags. The allowances need
only exist on U. The weighted maximum estimate is after integration
over the parent exterior. -/
def StripHits.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p n K : ℕ) (A C π : ℝ), 1 ≤ A → 1 ≤ C → 0 ≤ π →
    ∀ (U : Set Ω) (F : Fin p → Set Ω) (E M : Fin p → Fin n → ℤ → Set Ω),
      let L := ⌊2*(n:ℝ)*A^100⌋₊
      let Y := fun a => (F a).indicator (fun ω => (markLength (M a) K L ω:ℝ))
      NullMeasurableSet U P → P.real U ≤ C*π →
      (∀ a, NullMeasurableSet (F a) P ∧ Integrable (Y a) P ∧
        (∫ ω, Y a ω ∂P) ≤ 2*C*π*n*A^(-(65:ℝ)) ∧
        ∀ i, ∀ k ∈ shifts K, NullMeasurableSet (E a i k) P ∧ NullMeasurableSet (M a i k) P) →
      (∀ᵐ ω ∂P, ω ∈ U → ∃ ℓ : Fin p → Fin n → ℕ,
        (∑ a, ∑ i, (ℓ a i:ℝ)) ≤ C*A*p*n ∧
        ∀ a, (∀ i, {k | ω ∈ E a i k}.Finite ∧ {k | ω ∈ E a i k}.ncard ≤ ℓ a i) ∧
          ∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f →
            ∀ x : Fin (j+1) → ℤ, (∀ i, ω ∈ E a (f i) (x i)) →
              (∑ i : Fin j, (x i.succ - x i.castSucc).natAbs) ≤ 2 * ∑ i, ℓ a i) →
      (∀ a i, NullMeasurableSet (U ∩ F a ∩ stripHit K (E a i) (M a i)) P) ∧
      (∑ a, ∑ i, ∑ k ∈ shifts K, P.real (U ∩ F a ∩ E a i k)) ≤ C^2*π*A*p*n ∧
      (∑ a, ∑ i, P.real (U ∩ F a ∩ stripHit K (E a i) (M a i))) ≤
        (C^2+2*C)*π*p*n*A^(-(65:ℝ))

end TetrominoDeposition.Cell
