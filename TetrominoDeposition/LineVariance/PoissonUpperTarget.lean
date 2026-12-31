/-
Le Chen. B5 for T:line-variance, statement only. Poisson count error and transfer of the
linear bound to the line. Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.PoissonVarianceTarget
public import TetrominoDeposition.LineVariance.CountUpperTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- The conditional variance contributes at most 239440 times physical
time. The variance of the conditional mean vanishes in the width limit. -/
def PoissonUpper : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ t : Time,
      let Q := poissonMeasure (L * t)
      Integrable (countVariance L μ) Q ∧ MemLp (expectedHeight L μ) 2 Q ∧
      (∫ n, countVariance L μ n ∂Q) ≤ 239440 * (t : ℝ) ∧
      variance (expectedHeight L μ) Q ≤ 1380^2 * (t : ℝ) / L ∧
      poissonVariance L μ t ≤ 239440 * (t : ℝ) + 1380^2 * (t : ℝ) / L

/-- T:line-variance(b) for every joint mark law and every physical time. -/
def LineVarianceUpper.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      variance (fun ω => ((flow raise (N ω) (B ω) 0 0 t 0 : ℕ) : ℝ)) P ≤ 240000 * (t : ℝ)

/-- B4 suffices on the ring. Only the line conclusion calls for G3. -/
def PoissonUpperSupply.{u} : Prop :=
  CountVarianceUpper → CountMeanStep → PoissonUpper ∧
    (PoissonVarianceTransfer.{u} → LineVarianceUpper.{u})

end TetrominoDeposition.LineVariance
