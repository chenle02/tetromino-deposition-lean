/-
Le Chen. Lists of marked strips with bounded travel. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClipTranslationsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

namespace Chord

/-- A list of j+1 distinct children in order and one retained index
per child. The total travel uses absolute differences in strip units. -/
def stripLists (n j K L : ℕ) :
    Set ((Fin (j+1) → Fin n) × (Fin (j+1) → ℤ)) :=
  {p | StrictMono p.1 ∧ (∀ i, p.2 i ∈ shifts K) ∧
    (∑ i : Fin j, (p.2 i.succ - p.2 i.castSucc).natAbs) ≤ L}

/-- The list may be selected after observing the marks. -/
def markedList {Ω : Type*} {n : ℕ} (M : Fin n → ℤ → Set Ω) (j K L : ℕ) : Set Ω :=
  {ω | ∃ p ∈ stripLists n j K L, ∀ i, ω ∈ M (p.1 i) (p.2 i)}

end Chord

open Chord

/-- At fixed parent exterior, count before applying any probability
bound. The product bound on a deterministic list follows from the
one-child estimates and independence across distinct children. -/
def StripLists.{v} : Prop :=
  ∀ n j K L : ℕ,
    (stripLists n j K L).Finite ∧
    (stripLists n j K L).ncard ≤
      n.choose (j+1) * (2*K+1) * (2*L+(j+1)).choose (j+1) ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M : Fin n → ℤ → Set Ω) (p : ℝ), 0 ≤ p →
      (∀ i k, k ∈ shifts K → NullMeasurableSet (M i k) P) →
      (∀ q ∈ stripLists n j K L, P.real (⋂ i, M (q.1 i) (q.2 i)) ≤ p^(j+1)) →
      NullMeasurableSet (markedList M j K L) P ∧
      P.real (markedList M j K L) ≤ (2*(K:ℝ)+1) *
        (Real.exp 2 * n * (2*(L:ℝ)+(j+1:ℝ)) * p / (j+1:ℝ)^2)^(j+1)

end TetrominoDeposition.Cell
