/-
Le Chen. T:width-classification on the rate-one anchor clocks. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassificationTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

/-- The two widths on the same realization of the rate-one clocks.
The reader A orders the events before any choice of mark law. -/
def AnchorWidth.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L →
    ∃ A : SiteCounts L → ℕ → ZMod L, Measurable A ∧
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
        let p := interactionMass μ
        Realizable.{u} μ ∧
        (p = 0 → ∀ᵐ g ∂μ, pieceHeight g = 1 ∨ pieceHeight g = 4) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
            let C := sites L ∘ N
            let K := total ∘ C
            let Z := fun ω k => (A (C ω) k, B ω (0,k))
            let F := fun n : ℕ => ∫ ω, widthSq (height (Z ω) n) ∂P
            let H := fun t : Time => ∫ ω, widthSq (height (Z ω) (K ω t)) ∂P
            ClockLaw μ P N B A ∧ WidthCriterion F p ∧ WidthCriterion H p ∧
            (p = 0 →
              (∀ n, F n = (1 - 1 / (L : ℝ)) * ((n : ℝ) / L) * heightMoment μ 2) ∧
              (∀ t, H t = (1 - 1 / (L : ℝ)) * (t : ℝ) * heightMoment μ 2) ∧
              ∀ n, variance (originColumn Z n) P =
                n * (heightMoment μ 2 / L - heightMoment μ 1 ^ 2 / (L : ℝ) ^ 2))

end TetrominoDeposition.FiniteRing
