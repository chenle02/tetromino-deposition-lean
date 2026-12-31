/-
Le Chen. T:sh-order, U1. Specialize L:jar-variance and R:jar-scope to the two rules of T:sh-order
for the variance test in E:sh-chord-3. Book, Chapters 13 and 20. Statements only.
-/
module

public import TetrominoDeposition.TwoPieces.ShOrderTarget
public import TetrominoDeposition.LineVariance.LineVarianceTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.TwoPieces
open Graphical LineVariance

universe u

/-- The only positive mass is one. Only the bar uses edge-first contact. -/
def ShJarParameters : Prop :=
  leastMass (Measure.dirac squareMark) = 1 ∧ logPower (Measure.dirac squareMark) = 1 ∧
  leastMass (Measure.dirac barMark) = 1 ∧ logPower (Measure.dirac barMark) = 2

/-- The physical variance V at column zero. L is the logarithmic factor
in the denominator. The limit is over real time. -/
def PieceJarEstimate (c : ℝ) (L V : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → c * (t / (√(1 + t) * L t)) ≤ V t) ∧
  (∀ t : ℝ, 2 ≤ t → c * (t ^ (3 / 8 : ℝ) / L t) ≤ t ^ (-(1 / 8) : ℝ) * V t) ∧
  Tendsto (fun t : ℝ => t ^ (-(1 / 8) : ℝ) * V t) atTop atTop

/-- The catalogue flow supplies a flat solution on the given clocks.
Every solution of the specified rule satisfies the same variance test. -/
def PieceJarLower (rule : Rule ℕ) (g : Mark) (c : ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    PieceFlatSolution rule g P N (fun ω => lineHeight (N ω) (fun _ => g)) ∧
    ∀ H, PieceFlatSolution rule g P N H →
      (∀ t : Time, MemLp (fun ω => (H ω t 0 : ℝ)) 2 P) ∧
      PieceJarEstimate c L (fun t => variance (fun ω => (H ω t.toNNReal 0 : ℝ)) P)

/-- T:line-variance(c) supplies one positive constant before either clock space. Both models use
physical time and unscaled column height. -/
def ShJarTarget : Prop :=
  EveryJarLower.{u} →
    ∃ c : ℝ, 0 < c ∧
      PieceJarLower.{u} squareRule squareMark c (fun t => √(Real.log (2 + t))) ∧
      PieceJarLower.{u} barRule barMark c (fun t => Real.log (2 + t))

end TetrominoDeposition.TwoPieces
