/-
Le Chen. T:sh-order, P:sh-chord U2, unit B5. The full moment and the extreme chord. Statement
only. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.BoxesTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At the right edge, the sum of the two 80th norms is o(Mᵣ), uniformly
in the horizon. The running supremum K is bounded for all T ≥ 1. -/
def DecayAndBound (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (v : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
    MemLp (X μ N B v r) 80 P ∧ MemLp (Y μ N B v r) 80 P ∧
    eLpNorm (X μ N B v r) 80 P + eLpNorm (Y μ N B v r) 80 P ≤
      ENNReal.ofReal (ε * scale μ P N B v T r)) ∧
  ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → K μ P N B v T ≤ C

/-- **B5.** The full moment argument on the right, and the endpoint for either edge. In the
endpoint, the constant precedes the clock space. -/
def FullMoment.{w} : Prop :=
  (∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      IsChordSlope g 1 → (∃ p < 1, IsChordSlope g p) →
        DecayAndBound μ P N B (g 0)) ∧
  ChordExtreme.{w}

end TetrominoDeposition.Sh.ChordEdge
