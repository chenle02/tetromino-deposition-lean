/-
Le Chen. Changes of a chosen ramp under row replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTruncationTarget
public import TetrominoDeposition.Cell.StripRampTarget
public import TetrominoDeposition.Cell.StripPathTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- On two films use the first for the original clocks in MedianRamps.
Transfer its change estimate to every row splice of a fresh child on
three films. If both optimizers stay inside the retained rows the ramp
does not change. The range hypothesis includes both positions at jumps. -/
def StripReplacement : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    ∀ (T a l : Time) (v : SlideList), endsBy v l → a+l ≤ T →
      ∀ (u : ℝ) (b : Bool) (m z q M R π C S : ℝ),
        let P := ρ.prod ρ
        let D := fun p : Film × Film => tape p.1
        let F := recordScore T u ∘ D
        let Φ := rampTail b m z q
        (∀ (N' : Film × Film → Counts) (B' : Film × Film → Bits),
          MarkedClocks α P N' B' →
          let D' := fun p => (N' p,marks (B' p))
          let F' := recordScore T u ∘ D'
          (∀ᵐ p ∂P, clipRecord 0 a (D p) = clipRecord 0 a (D' p) ∧
            clipRecord (a+l) (T-(a+l)) (D p) = clipRecord (a+l) (T-(a+l)) (D' p)) →
          changeRamp P F (Φ ∘ F) F' (Φ ∘ F') M R π C S) →
        let X := refreshChild a l v
        let G := fun f => rampReader T u b m z q (frames f,flags f)
        let Q := ρ.prod (ρ.prod ρ)
        let Δ := fun (A : Set ℤ) (p : Film × Film × Film) =>
          G (X p.1 p.2.1) - G (X p.1 (spliceRows A p.2))
        (∀ A, Measurable (Δ A) ∧ MemLp (Δ A) 2 Q ∧
          excessMoments Q (Δ A) M R π C S) ∧
        ∀ (j i W K : ℕ) (ν r : ℝ), i < j → (j:Time)*l = T → (i:Time)*l = a →
          0 < W → 0 ≤ r → r < (K:ℝ)*W →
          (∃ H : Finset Time, ∀ t ∈ Ioc 0 l, t ∉ H →
            kickAt v t = ⌊-ν*((T:ℝ)-a)+ν*t⌋) →
          ∀ E : Set Film, MeasurableSet E →
            (∀ f ∉ E, ∀ x k, optimalPieces (frames f) (marks (flags f)) u T l j x k →
              ∀ p ∈ piecePositions (frames f) (marks (flags f)) T ν a (a+l)
                (x i) (x (i+1)) (k i), |p| ≤ r) →
            let Y := Δ (retainedRows W K)
            Q.real {p | Y p ≠ 0} ≤ 2 * ρ.real E ∧
              (∫ p, Y p ^ 2 ∂Q) ≤ 2 * ρ.real E * M^2 + C*R^(-(8000:ℝ))*S^2*π

end TetrominoDeposition.Cell
