/-
Le Chen. Mark probabilities from strip square bounds. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripListsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell

namespace Chord

def stripMark {Ω : Type*} {n : ℕ} (D : Fin n → ℤ → Ω → ℝ)
    (A S : ℝ) (i : Fin n) (k : ℤ) : Set Ω :=
  {ω | A^(-(20:ℝ))*S < |D i k ω|}

end Chord

open Chord

/-- At fixed parent exterior, only the fields of distinct children
are independent. A is the large base, S the child scale, and r the
half-width of the translation average. -/
def StripMarks.{v} : Prop :=
  ∀ (n r : ℕ) (A S : ℝ), 1 ≤ A → 0 < S → A^300 ≤ 2*(r:ℝ)+1 →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (D : Fin n → ℤ → Ω → ℝ),
      iIndepFun (fun i ω k => D i k ω) P →
      (∀ i k, Measurable (D i k) ∧ (∀ᵐ ω ∂P, |D i k ω| ≤ 4*(A^2*S)) ∧
        (∫ ω, D i k ω ^ 2 ∂P) ≤ 4*(A^2*S)^2 / (2*(r:ℝ)+1)) →
      let M := stripMark D A S
      let p := 4*A^(-(256:ℝ))
      (∀ i k, MeasurableSet (M i k) ∧ P.real (M i k) ≤ p) ∧
      (∀ j : ℕ, ∀ f : Fin (j+1) → Fin n, StrictMono f → ∀ x : Fin (j+1) → ℤ,
        P.real (⋂ i, M (f i) (x i)) ≤ p^(j+1)) ∧
      ∀ j K L : ℕ, NullMeasurableSet (markedList M j K L) P ∧
        P.real (markedList M j K L) ≤ (2*(K:ℝ)+1) *
          (Real.exp 2 * n * (2*(L:ℝ)+(j+1:ℝ)) * p / (j+1:ℝ)^2)^(j+1)

end TetrominoDeposition.Cell
