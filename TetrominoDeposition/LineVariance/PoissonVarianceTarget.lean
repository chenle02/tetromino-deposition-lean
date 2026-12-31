/-
Le Chen. Common input from G3 for the variance bounds in T:line-variance. At each fixed time the
count mixture on rings converges to the variance on the line. Book, Chapter 5. Statement only.
-/
module

public import TetrominoDeposition.LineVariance.ReverseInsertionTarget
public import TetrominoDeposition.Graphical.Reader

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- Variance by conditioning on the number of launches. Both terms use
the same Poisson law of mean L times physical time. -/
def poissonVariance (L : ℕ) [NeZero L] (μ : Measure Mark) (t : Time) : ℝ :=
  (∫ n, countVariance L μ n ∂poissonMeasure (L * t)) +
    variance (expectedHeight L μ) (poissonMeasure (L * t))

/-- G3 input. Ring widths run through all integers from nine onwards.
The line height starts at time zero from the flat zero profile. -/
def PoissonVarianceTransfer.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ t : Time,
      Tendsto (fun i : ℕ => poissonVariance (i + 9) μ t) atTop
        (𝓝 (variance (fun ω => ((flow raise (N ω) (B ω) 0 0 t 0 : ℕ) : ℝ)) P))

end TetrominoDeposition.LineVariance
