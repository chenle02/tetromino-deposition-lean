/-
Le Chen. Flat variance from curvature and the two successive intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.FlatOrderTarget
public import TetrominoDeposition.Endgame.CurvatureTarget
public import TetrominoDeposition.Endgame.DoubleCurvatureTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

/-- Use one reference measure and one profile law for the response and both
gain covariances. The common variance bounds concern all flat solutions
in universe u. The reference space may lie in a different universe w. -/
def ResponseOrder.{u,w} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), S.Physical v →
    Cell.DirectionBounds.{u} α v S.B → Cell.TwoProfileBounds.{u} α S.B →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) (D : LocalData Ω),
    D.B = (fun n : ℕ => S.B (n : ℝ)) →
    ∀ (ν : Gaussian.Law) (d : ℝ≥0), 0 < d → CurvatureBounds μ D ν d →
    ∀ ε e : ℝ, 0 < ε → 5 * ε < e →
    ∀ (P Q : ℕ → Measure Three.Point) [∀ n, IsProbabilityMeasure (P n)]
      [∀ n, IsProbabilityMeasure (Q n)] (U V : ℕ → ℝ),
    Doubling.Compared P Q ε e →
    Doubling.Restriction D.B P U → Doubling.Restriction D.B Q V →
    Doubling.Fresh (D.gainCov μ ν) (Doubling.radius D.B ε) V →
    Doubling.Far (D.gainCov μ ν) (Doubling.radius D.B ε) U →
    CommonFlatOrder.{u} α ∧ Ring.Crossover.FlatOrder.{u} α

end TetrominoDeposition.Endgame
