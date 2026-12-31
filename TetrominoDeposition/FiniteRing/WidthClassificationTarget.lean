/-
Le Chen. T:width-classification, criterion for saturation. Book, Chapter 7. Statement only.
-/
module

public import TetrominoDeposition.FiniteRing.FullGainTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring

/-- Separate tests for boundedness and convergence to a finite limit. -/
def WidthCriterion {ι : Type} [Preorder ι] (a : ι → ℝ) (p : ℝ) : Prop :=
  ((∃ C : ℝ, ∀ t, |a t| ≤ C) ↔ 0 < p) ∧
  ((∃ c : ℝ, Tendsto a atTop (𝓝 c)) ↔ 0 < p)

/-- E:uncoupled-width uses the height of a single piece from the jar. -/
def heightMoment (μ : Measure Mark) (k : ℕ) : ℝ :=
  ∫ g, (pieceHeight g : ℝ) ^ k ∂μ

/-- T:width-classification. The Poisson count has mean L times the
observation time and is independent of the letter stream at each time. -/
def WidthClassification.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    let p := interactionMass μ
    (p = 0 → ∀ᵐ g ∂μ, pieceHeight g = 1 ∨ pieceHeight g = 4) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Stream L), IID P (letterLaw L μ) Z →
      let A := fun n : ℕ => ∫ ω, widthSq (height (Z ω) n) ∂P
      WidthCriterion A p ∧
      (p = 0 → ∀ n : ℕ,
        A n = (1 - 1 / (L : ℝ)) * ((n : ℝ) / L) * heightMoment μ 2 ∧
        variance (originColumn Z n) P =
          n * (heightMoment μ 2 / L - heightMoment μ 1 ^ 2 / (L : ℝ) ^ 2)) ∧
      (∀ N : Time → Ω → ℕ, (∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧
        HasLaw (N t) (poissonMeasure (L * t)) P) →
        WidthCriterion (fun t => ∫ ω, widthSq (height (Z ω) (N t ω)) ∂P) p) ∧
      (p = 0 → ∀ (t : Time) (N : Ω → ℕ), Measurable N → IndepFun N Z P →
        HasLaw N (poissonMeasure (L * t)) P →
        (∫ ω, widthSq (height (Z ω) (N ω)) ∂P) =
          (1 - 1 / (L : ℝ)) * (t : ℝ) * heightMoment μ 2)

end TetrominoDeposition.FiniteRing
