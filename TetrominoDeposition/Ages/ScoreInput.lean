/-
Le Chen. Probability, speed and gradient inputs for the conditional estimates. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.Gap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

open scoped Topology

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Quantiles of the affine score, with the infimum convention at atoms.
Subtracting a deterministic linear function translates the quantile. -/
def Quantiles (a : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ a+1 → ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r →
    ∃ M : ℝ, ∀ p ∈ Icc 0 r,
      let A := {x : ℝ | X.law.real {ω | x < X.score 0 p u 0 ω} ≤ δ}
      IsLeast A (sInf A) ∧ |sInf A| ≤ M

def ScoreBounds (a c C : ℝ) : Prop :=
  (∀ u : ℝ, |u| ≤ a+1 →
    (∀ p : ℝ, 0 ≤ p → Integrable (X.score 0 p u 0) X.law ∧
      X.mean p u ≤ p * X.speed u ∧ X.fluct p u ≤ C * Real.sqrt p) ∧
    ContinuousOn (fun p => X.fluct p u) (Ici 0) ∧
    Tendsto (fun p => X.mean p u / p) atTop (𝓝 (X.speed u)) ∧
    ∀ p : ℝ, 0 < p → ∀ z : ℝ, 0 ≤ z →
      X.law.real {ω | z < |X.score 0 p u 0 ω - X.mean p u|} ≤
        2 * Real.exp (-c * min (z^2/p) z)) ∧
  ∀ p : ℝ, 0 ≤ p → ∀ z : ℝ, C*(1+p) ≤ z →
    X.law.real {ω | ∃ (x : ℤ) (q : ℝ), X.HasScore 0 p 0 x 0 ω q ∧
      (z < |(x : ℝ)| ∨ z < |q|)} ≤ C * Real.exp (-c*z)

/-- Strictness and the earlier modulus on a band containing [-4a,4a]. -/
def SpeedInput (a γ C : ℝ) : Prop :=
  ConvexOn ℝ univ X.speed ∧ StrictConvexOn ℝ (Icc (-4*a) (4*a)) X.speed ∧
  (∀ u, X.speed (-u) = X.speed u) ∧ (∀ u v, |X.speed u - X.speed v| ≤ |u-v|) ∧
  X.speed 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 4*a →
    DifferentiableAt ℝ X.speed u ∧
    ∀ v : ℝ, |v| ≤ 4*a → |deriv X.speed u - deriv X.speed v| ≤ C * |u-v|^γ

/-- The earlier first moment and contraction under a common extension.
The second inequality only decreases the distance when both ages grow. -/
def GradientInput (a C : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ a →
    (∀ t : ℝ, 0 ≤ t → Integrable (X.gradient 0 t u 0) X.law ∧
      (∫ ω, |X.gradient 0 t u 0 ω - u| ∂X.law) ≤ C) ∧
    ∀ T : ℝ, 0 ≤ T → ∀ t : ℝ, T ≤ t → ∀ s : ℝ, 0 ≤ s →
      X.ageDistance u (t+s) (T+s) ≤ X.ageDistance u t T

/-- Only the flat lower bound is needed for the power gap. -/
def InitialGrowth (c t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t →
    c * t^((1:ℝ)/4) / Real.log (2+t)^2 ≤ X.fluct t 0

end Diagram

end TetrominoDeposition.Ages
