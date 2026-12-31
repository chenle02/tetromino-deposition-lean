/-
Le Chen. Statements only: L:mix-curvature (E:mix-34), the second slope
derivative of the mean gain from a Gaussian walk, and L:mix-double (E:mix-36), its doubling,
with constants common to all fractions 0 < α ≤ 1. Ages are integers on the sticky clock: the
age n is the physical time n / α. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MaximaTarget
public import TetrominoDeposition.Mix.ComparisonTarget
public import TetrominoDeposition.Endgame.CurvatureTarget
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Profile)
open Ages (Diagram)
open Gaussian (Walk)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- F(h) = E Γ_s(0; P + h ·), the mean gain at the site 0 and the sticky age s from the profile
with the slope h added. The profile has the law ξ and is independent of the clocks. -/
def leanMean (ξ : Gaussian.Law) (s h : ℝ) : ℝ :=
  ∫ z, X.current s 0 (fun i => z.1 i + h * (i:ℝ), z.2) ∂ξ.prod X.law

/-- The response R(s) = F''(0). That F has two continuous derivatives near zero is part of
`UniformResponse`. -/
def responseAt (ξ : Gaussian.Law) (s : ℝ) : ℝ := deriv (deriv (leanMean X ξ s)) 0

/-- The covariance of the gain Γ_s(0; P) with (P_r - P_{-r})². -/
def squareCov (ξ : Gaussian.Law) (s : ℝ) (r : ℕ) : ℝ :=
  covariance (X.current s 0) (fun z => Endgame.deltaWalk r z.1 ^ 2) (ξ.prod X.law)

end OneDiagram

/-- **L:mix-curvature** in sticky units. For a walk ξ of variance D in [lo, hi] and every integer
age n ≥ n₀, with A the scale at n: the mean gain is integrable and twice continuously
differentiable in the slope near zero, c A³ ≤ R(n) ≤ C A³, and for every power m > 0 and every
integer r ≥ A² the covariance formula for D² R(n) has an error of at most H m A³ (r/A²)^(-m). The
constants depend only on lo and hi. The first age n₀ does not depend on m or r. -/
def UniformResponse.{v} : Prop :=
  ∀ lo hi : ℝ≥0, 0 < lo → lo ≤ hi →
    ∃ (c C : ℝ) (H : ℝ → ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ (∀ m, 0 < H m) ∧ 1 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (D : ℝ≥0), lo ≤ D → D ≤ hi →
      ∀ (ξ : Gaussian.Law) [IsProbabilityMeasure ξ], Walk ξ D →
      ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
        (∀ᶠ h : ℝ in 𝓝 0, Integrable
          (fun z => X.current n 0 (fun i => z.1 i + h * (i:ℝ), z.2)) (ξ.prod X.law)) ∧
        ContDiffAt ℝ 2 (leanMean X ξ n) 0 ∧
        c * A ^ 3 ≤ responseAt X ξ n ∧ responseAt X ξ n ≤ C * A ^ 3 ∧
        ∀ m : ℝ, 0 < m → ∀ r : ℕ, A ^ 2 ≤ r →
          |(D:ℝ) ^ 2 * responseAt X ξ n - squareCov X ξ n r| ≤
            H m * A ^ 3 * ((r:ℝ) / A ^ 2) ^ (-m)

/-- **E:mix-35** as a hypothesis on one pair of laws: at every integer age n ≥ N, with A the scale
at n, the expected maxima of ν and ξ over any nonempty set of sites within n^γ A² of zero, with
any real offers, differ by at most K A n^(-e). -/
def MaximaClose {S : Type*} [MeasurableSpace S] (X : Diagram S) (ν ξ : Gaussian.Law)
    (γ e K : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ) (A : ℝ), N ≤ n → IsScale X n A → ∀ (I : Finset ℤ) (hI : I.Nonempty),
    (∀ i ∈ I, |(i:ℝ)| ≤ (n:ℝ) ^ γ * A ^ 2) → ∀ f : ℤ → ℝ,
      MaxClose ν ξ I hI f (K * A * (n:ℝ) ^ (-e))

/-- **L:mix-double** in sticky units. Suppose E:mix-35 holds for a flat limit ν and a walk ξ of
variance D in [lo, hi]. Then the response of the same walk satisfies |R(2n) - 2 R(n)| ≤
K' n^(-δ) A³ at every integer age n ≥ n₀, with A the scale at n. The constants δ, K' and n₀ depend
only on lo, hi and the constants of E:mix-35. -/
def UniformDoubling.{v} : Prop :=
  ∀ (lo hi : ℝ≥0) (γ e K : ℝ) (N : ℕ), 0 < lo → lo ≤ hi → 0 < γ → 0 < e → 0 < K →
    ∃ (δ K' : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 < K' ∧ 1 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ)),
      X.FlatLimit ν → ∀ D : ℝ≥0, lo ≤ D → D ≤ hi →
      ∀ (ξ : Gaussian.Law) [IsProbabilityMeasure ξ], Walk ξ D → MaximaClose X ν ξ γ e K N →
      ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
        |responseAt X ξ (2 * n) - 2 * responseAt X ξ n| ≤ K' * (n:ℝ) ^ (-δ) * A ^ 3

/-- L:mix-curvature from E:mix-10 (B7), E:mix-11 (B8) and L:mix-local (G2). -/
def ResponseSupply.{v} : Prop :=
  UniformDisplacement.{v} → UniformDirections.{v} → UniformRestriction.{v} → UniformResponse.{v}

/-- L:mix-double from the scale, L:mix-profile (upper half, with the invariance of the profile),
L:mix-local (G2) and L:mix-curvature. -/
def DoublingSupply.{v} : Prop :=
  UniformScale.{v} → UniformProfileUpper.{v} → UniformRestriction.{v} → UniformResponse.{v} →
    UniformDoubling.{v}

end TetrominoDeposition.Mix
