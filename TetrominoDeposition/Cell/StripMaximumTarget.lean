/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMarksTarget
public import TetrominoDeposition.Cell.ScaleTrackingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

namespace Chord

/-- An absent length contributes zero. The empty maximum is zero. -/
def markLength {Ω : Type*} {n : ℕ} (M : Fin n → ℤ → Set Ω) (K L : ℕ) (ω : Ω) : ℕ :=
  (Finset.range n).sup fun j => (markedList M j K L).indicator (fun _ => j+1) ω

end Chord

open Chord

/-- At fixed parent exterior, for all sufficiently large H depending only
on the travel constant. Here A is the base and n the number of children.
K bounds the absolute strip index and L the total travel. -/
def StripMaximum.{v} : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ᶠ H : ℝ in atTop,
    let A := base H
    let R := periodRatio H
    ∀ (n r K L : ℕ) (S : ℝ), (n:ℝ) = A^2000 → 0 < S →
      A^300 ≤ 2*(r:ℝ)+1 → (K:ℝ) ≤ R^10 → (L:ℝ) ≤ C*n*A^100 →
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (D : Fin n → ℤ → Ω → ℝ),
        iIndepFun (fun i ω k => D i k ω) P →
        (∀ i k, Measurable (D i k) ∧ (∀ᵐ ω ∂P, |D i k ω| ≤ 4*(A^2*S)) ∧
          (∫ ω, D i k ω ^ 2 ∂P) ≤ 4*(A^2*S)^2 / (2*(r:ℝ)+1)) →
        let M := stripMark D A S
        let Y := markLength M K L
        Integrable (fun ω => (Y ω : ℝ)) P ∧
        (∀ ω, Y ω ≤ n) ∧ (∀ j < n, ∀ ω ∈ markedList M j K L, j+1 ≤ Y ω) ∧
        (∫ ω, (Y ω : ℝ) ∂P) ≤ 2*n*A^(-(65:ℝ))

end TetrominoDeposition.Cell
