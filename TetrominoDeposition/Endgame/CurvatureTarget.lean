/-
Le Chen. Change of slope at a fixed positive sticky fraction on the line. Book, Chapter 16.
The book credits Sections 33, 38 and 39 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Endgame.LocalTarget
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Covariance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω]

def deltaWalk (r : ℕ) (X : Profile ℝ) : ℝ := X r - X (-(r : ℤ))

namespace LocalData

variable (D : LocalData Ω)

def tiltValue (t : ℕ) (p : ℝ) (w : Ω × Profile ℝ) : ℝ :=
  height (D.N w.1) (D.A w.1) t 0 (fun i => w.2 i + p * (i : ℝ)) - (t : ℝ) * D.v

def slopeMean (P : Measure Ω) (ν : Gaussian.Law) (t : ℕ) (p : ℝ) : ℝ :=
  ∫ w, D.tiltValue t p w ∂P.prod ν

/-- The response is the second derivative of the mean in physical units.
Its existence is part of CurvatureBounds. -/
def response (P : Measure Ω) (ν : Gaussian.Law) (t : ℕ) : ℝ :=
  deriv (deriv (D.slopeMean P ν t)) 0

def gainCov (P : Measure Ω) (ν : Gaussian.Law) (t r : ℕ) : ℝ :=
  covariance (D.gain t 0) (fun w => (deltaWalk r w.2) ^ 2) (P.prod ν)

end LocalData

/-- The specialization of the two directions to a fixed output at zero.
The auxiliary coordinate may be shared. No independent signs are required. -/
def EndDirections (P : Measure Ω) (D : LocalData Ω) : Prop :=
  let U := P.prod (volume.restrict (Icc (0 : ℝ) 1))
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    ∃ Z Q : Bool → Ω × ℝ → ℤ,
      (∀ τ, AEMeasurable (Z τ) U ∧ AEMeasurable (Q τ) U) ∧
      (∀ᵐ w ∂U, ∀ τ, Q τ w ∈ weightsAt (D.N w.1) (marks (D.A w.1)) 0 t (Z τ w) 0) ∧
      ∀ τ : Bool, Integrable (fun w => (Z τ w : ℝ)) U ∧
        c * D.width t ≤ (if τ then 1 else -1) * ∫ w, (Z τ w : ℝ) ∂U ∧
        let E := fun w => Real.exp (c * (|(Z τ w : ℝ)| / D.width t +
          max 0 ((t : ℝ) * D.v - Q τ w) / D.B t))
        Integrable E U ∧ (∫ w, E w ∂U) ≤ C

/-- The derivative is taken at each fixed age. Only the two estimates
have large-age thresholds. The covariance estimate is uniform in r. -/
def CurvatureBounds (P : Measure Ω) (D : LocalData Ω) (ν : Gaussian.Law) (d : ℝ≥0) : Prop :=
  (∀ t : ℕ, (∀ᶠ p : ℝ in 𝓝 0, Integrable (D.tiltValue t p) (P.prod ν) ∧
      DifferentiableAt ℝ (D.slopeMean P ν t) p) ∧
    HasDerivAt (deriv (D.slopeMean P ν t)) (D.response P ν t) 0) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    c * D.B t ^ 3 ≤ D.response P ν t ∧ D.response P ν t ≤ C * D.B t ^ 3) ∧
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, D.width t ≤ r →
    |(d : ℝ) ^ 2 * D.response P ν t - D.gainCov P ν t r| ≤
      C * D.B t ^ 3 * ((r : ℝ) / D.width t) ^ (-M)

/-- L:tt-curvature. One law of the two-sided walk and one fixed variance
for every age and every radius. -/
def ConditionalCurvature.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν] (d : ℝ≥0), 0 < d → Gaussian.Walk ν d →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (D : LocalData S), MarkedClocks α P D.N D.A →
      D.v = velocity P D.N (marks ∘ D.A) 0 →
      Scales D → EndDirections P D →
      LocalBounds P D ν → CurvatureBounds P D ν d

end TetrominoDeposition.Endgame
