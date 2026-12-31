/-
Le Chen. Statement only: L:mix-a7 (E:mix-10), the displacement of the
flat best paths and the loss in score, with constants common to all fractions 0 < α ≤ 1. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ProfileTarget
public import TetrominoDeposition.Ages.PathTest

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- A is the inverse scale A_s of L:mix-units at the sticky age s: s K(1/A) = A, where
K(u) = g(u) - g(0) is the gain of the sticky speed. The path test needs a slope 1/A of at most
one, so A ≥ 1 is part of the definition. It holds from some age on. -/
def IsScale (s A : ℝ) : Prop :=
  1 ≤ A ∧ s * (X.speed (1 / A) - X.speed 0) = A

/-- Some flat winner to the site 0 at the sticky age r starts farther than R from 0. Every winner
counts, also at a tie. -/
def startsFar (r R : ℝ) : Set S :=
  {ω | ∃ x : ℤ, R < |(x : ℝ)| ∧ X.HasScore 0 r 0 x 0 ω (X.score 0 r 0 0 ω)}

/-- **L:mix-a7** in sticky units. With A the scale at the age s, one event covers all suffixes
that end at s, all starts and all ends in a deterministic interval of length at most 2A²: the
score of a path exceeds r g by zA less the penalty |x - y| / (2A). The flat score at each age
r ≤ s is within zA of r g, its winners start within zA², and its distance from r g has second
moment at most (DA)². The three probabilities are at most C exp(-c z) for every z > 0. -/
def UniformDisplacement.{v} : Prop :=
  ∃ D c C : ℝ, 0 < D ∧ 0 < c ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), 1 ≤ s → IsScale X s A →
      (∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
        X.law.real (X.excess 0 s (1 / A) A 0 s z i j) ≤ C * Real.exp (-(c * z))) ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ s →
        (∀ z : ℝ, 0 < z →
          X.law.real {ω | z * A < |X.score 0 r 0 0 ω - r * X.speed 0|} ≤
              C * Real.exp (-(c * z)) ∧
          X.law.real (startsFar X r (z * A ^ 2)) ≤ C * Real.exp (-(c * z))) ∧
        Integrable (fun ω => (X.score 0 r 0 0 ω - r * X.speed 0) ^ 2) X.law ∧
        ∫ ω, (X.score 0 r 0 0 ω - r * X.speed 0) ^ 2 ∂X.law ≤ (D * A) ^ 2

/-- The unit B7: only the upper half of L:mix-profile is an input. The gain of L:mix-n-g02 and
the lower bound for the profile are not used. -/
def DisplacementSupply.{v} : Prop :=
  UniformFlatOscillation.{v} → UniformProfileUpper.{v} → UniformDisplacement.{v}

end TetrominoDeposition.Mix
