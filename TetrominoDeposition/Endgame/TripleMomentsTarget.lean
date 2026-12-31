/-
Le Chen. Absolute moments of the two normalized triples. Book, Chapter 16 in the argument for
L:tt-double.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TetrominoDeposition.Endgame.DoubleCurvatureTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

namespace Triple

/-- The gains at 0, r and -r have age n. Only gainTwo has age 2n.
The loss is G minus the gain restricted at the middle time. -/
inductive Middle
  | gainZero | gainPlus | gainMinus | gainTwo | walkPlus | walkMinus | loss

/-- The gain and its restriction loss refer to the second interval. -/
inductive Fresh
  | gain | walkPlus | walkMinus | loss

/-- The moment constant and threshold may depend on the order and coordinate. -/
def AtScale {ι : Type} (μ : ℕ → Measure (ι → ℝ)) (i : ι) (u : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    Integrable (fun x => |x i| ^ q) (μ n) ∧
    (∫ x, |x i| ^ q ∂μ n) ≤ C * (u n) ^ q

def Gains (μ : ℕ → Measure (Middle → ℝ)) (ν : ℕ → Measure (Fresh → ℝ))
    (b : ℕ → ℝ) : Prop :=
  AtScale μ .gainZero b ∧ AtScale μ .gainPlus b ∧ AtScale μ .gainMinus b ∧
    AtScale μ .gainTwo b ∧ AtScale ν .gain b

def Endpoints (μ : ℕ → Measure (Middle → ℝ)) (ν : ℕ → Measure (Fresh → ℝ))
    (r : ℕ → ℕ) : Prop :=
  let s := fun n => Real.sqrt (r n)
  AtScale μ .walkPlus s ∧ AtScale μ .walkMinus s ∧
    AtScale ν .walkPlus s ∧ AtScale ν .walkMinus s

/-- Only bounded moments of the two losses in physical units are needed. -/
def Losses (μ : ℕ → Measure (Middle → ℝ)) (ν : ℕ → Measure (Fresh → ℝ)) : Prop :=
  AtScale μ .loss (fun _ => 1) ∧ AtScale ν .loss (fun _ => 1)

/-- X in the order of the book. The middle profile is pinned at zero. -/
def middle (B : ℝ) (x : Middle → ℝ) : Three.Point :=
  ![(x .gainTwo - x .gainZero - x .loss) / B,
    (x .walkPlus + x .gainPlus - x .gainZero) / B,
    (x .walkMinus + x .gainMinus - x .gainZero) / B]

/-- X' uses the two endpoints of the fresh walk directly. -/
def fresh (B : ℝ) (x : Fresh → ℝ) : Three.Point :=
  ![(x .gain - x .loss) / B, x .walkPlus / B, x .walkMinus / B]

end Triple

/-- Conditional moment inputs to DoubleMoments for the same P, Q and ε.
The two observations have separate laws and need no coupling. -/
def TripleMoments : Prop :=
  ∀ (b : ℕ → ℝ) (ε : ℝ), 0 < ε → Doubling.Scale b →
    ∀ (μ : ℕ → Measure (Triple.Middle → ℝ)) (ν : ℕ → Measure (Triple.Fresh → ℝ))
      [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
      (P Q : ℕ → Measure Three.Point) [∀ n, IsProbabilityMeasure (P n)]
      [∀ n, IsProbabilityMeasure (Q n)],
    Triple.Gains μ ν b → Triple.Endpoints μ ν (Doubling.radius b ε) → Triple.Losses μ ν →
    (∀ᶠ n : ℕ in atTop, P n = (μ n).map (Triple.middle (b n)) ∧
      Q n = (ν n).map (Triple.fresh (b n))) →
    Three.Moments P ε ∧ Three.Moments Q ε

end TetrominoDeposition.Endgame
