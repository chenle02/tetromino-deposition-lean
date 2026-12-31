/-
Le Chen. The two nearby scores test and the simultaneous suffix penalty. Book, Chapters 14 and
16.
-/
module

public import TetrominoDeposition.Ages.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The neighbouring tilts use the central speed and a common diagram. -/
def TestAt (η u r l H : ℝ) : Prop :=
  (∀ p ∈ Icc 0 r, (∫ ω, |X.score 0 p u 0 ω - p * X.speed u| ∂X.law) ≤ H) ∧
  Integrable (fun ω => (X.rise u r (H/l) ω)^2) X.law ∧
  (∫ ω, (X.rise u r (H/l) ω)^2 ∂X.law) ≤ H^2 ∧
  X.law.real {ω | H < X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
    2*r*X.speed u} ≤ η

/-- One exceptional event over every suffix ending at e, all sites in a
deterministic interval and all reachable starts. -/
def excess (u r l H ξ e z : ℝ) (i j : ℤ) : Set Ω :=
  {ω | ∃ p ∈ Icc 0 r, ∃ y ∈ Icc i j, ∃ (x : ℤ) (q : ℝ),
    X.HasScore (e-p) p u x y ω q ∧
    z * H < q - p * X.speed u + (l/2) * |(x : ℝ) - y - ξ*p|}

def Tails (c C u r l H ξ : ℝ) : Prop :=
  ∀ e : ℝ, r ≤ e → ∀ z : ℝ, 1 ≤ z →
    (∀ i j : ℤ, i ≤ j → (j : ℝ) - i ≤ H/l →
      X.law.real (X.excess u r l H ξ e z i j) ≤ C * Real.exp (-c*z)) ∧
    (∀ p ∈ Icc 0 r, X.law.real {ω | z * H < p * X.speed u -
      X.score (e-p) p u 0 ω} ≤ C * Real.exp (-c*z))

/-- No envelope or admissibility hypothesis. The drift is deterministic
before choosing the box, the end time and the tail parameter. -/
def PathTest (a η A c C : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ a → ∀ r : ℝ, 1 ≤ r → ∀ l ∈ Ioc (0 : ℝ) 1,
  ∀ H : ℝ, 1 ≤ H → X.TestAt η u r l H →
    r * X.curvature u (l/4) ≤ A * H ∧
    ∃ ξ : ℝ, (u = 0 → ξ = 0) ∧ X.Tails c C u r l H ξ

end Diagram

end TetrominoDeposition.Ages
