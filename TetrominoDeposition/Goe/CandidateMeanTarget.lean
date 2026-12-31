/-
Le Chen. Candidate half of L:goe-drift, U7 of T:goe-flat. Intermediate statements for the
moving dyadic cut (Chapter 18).
-/
module

public import TetrominoDeposition.Goe.FlatFromReferenceLinks
public import TetrominoDeposition.Endgame.CurvatureTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Goe.FlatTransfer

/-- CM1. One scale for the Gaussian input, with the estimates of L:tt-local
and E:tt-gauss-cov. The upper scale estimate is needed only at powers of two.
The response here is the uncentred one from the definition of Λ. -/
def DyadicEstimates : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
    Mix.PhysicalSpeed.{0} α v → StepVarianceAt.{0} α D → ResponseAt.{0} α D Λ →
    0 < D → 0 < Λ →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (N : T → Graphical.Counts) (A : T → Cell.Bits), MarkedClocks α μ N A →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν D →
    ∃ b : ℕ → ℝ,
      let X : Endgame.LocalData T := ⟨N, A, v 0, b⟩
      Endgame.Scales X ∧ Endgame.LocalBounds μ X ν ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
        b (2 ^ j) ^ 3 ≤ C * (2 : ℝ) ^ j ∧
        ∀ r : ℕ, X.width (2 ^ j) ≤ r →
          |(D : ℝ) ^ 2 * slopeResponse μ N A ν (2 ^ j) - X.gainCov μ ν (2 ^ j) r| ≤
            C * (2 : ℝ) ^ j * (X.width (2 ^ j) / r)

/-- The two factors use the same Brownian sample, independent of the field.
The current at zero uses the full real line and zero input drift. -/
def currentCov {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (K : Ω → Field) (Q : Measure S) (B : S → ℝ → ℝ) (h L : ℝ) : ℝ :=
  covariance (fun w : Ω × S => forward (step h (K w.1)) (B w.2) 0)
    (fun w => (B w.2 L - B w.2 (-L)) ^ 2) (P.prod Q)

/-- CM2. Joint passage to the continuum for the covariance at a moving
physical age and radius. Only their scaled limits must be positive. -/
def CovarianceConvergence : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ D : ℝ≥0, 0 < D →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (X : Endgame.LocalData T), MarkedClocks α μ X.N X.A →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν D →
      Endgame.Scales X → Endgame.LocalBounds μ X ν →
    ∀ n : ℕ → ℝ, (∀ j, 0 < n j) → Tendsto n atTop atTop →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
      CandidateField P K → LatticeLimit μ X.N X.A X.v n P K → Evolution P K D →
    ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (B : S → ℝ → ℝ),
      LineBrownian Q D B →
    ∀ (m r : ℕ → ℕ) (h L : ℝ), 0 < h → 0 < L →
      Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 h) →
      Tendsto (fun j => (r j : ℝ) / n j ^ (2 / 3 : ℝ)) atTop (𝓝 L) →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, X.B (m j) ^ 3 ≤ C * (m j : ℝ)) →
      Tendsto (fun j => X.gainCov μ ν (m j) (r j) / n j) atTop
        (𝓝 (currentCov P K Q B h L))

/-- At durations t = h / 2^k the half-width √t is large compared with t^(2/3).
There is no lattice scale left in this limit. -/
def ShortResponse {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : Ω → Field)
    (D : ℝ≥0) (Λ h : ℝ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q] (B : S → ℝ → ℝ),
    LineBrownian Q D B →
    Tendsto (fun k : ℕ =>
      let t := h / (2 : ℝ) ^ k
      currentCov P K Q B t (Real.sqrt t) / t)
      atTop (𝓝 ((D : ℝ) ^ 2 * Λ))

/-- CM3. First send the lattice scale to infinity for each fixed k, then
send k to infinity. The same lattice subsequence gives every duration. -/
def DyadicResponse : Prop :=
  DyadicEstimates → CovarianceConvergence →
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
    Mix.PhysicalSpeed.{0} α v → StepVarianceAt.{0} α D → ResponseAt.{0} α D Λ →
    0 < D → 0 < Λ →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (N : T → Graphical.Counts) (A : T → Cell.Bits), MarkedClocks α μ N A →
    ∀ n : ℕ → ℝ, (∀ j, 0 < n j) → Tendsto n atTop atTop →
    ∀ h ∈ Icc (1 : ℝ) 2, Tendsto (fun j => dyadicTime (n j)) atTop (𝓝 h) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : Ω → Field),
      CandidateField P K → LatticeLimit μ N A (v 0) n P K → Evolution P K D →
      ShortResponse P K D Λ h

end TetrominoDeposition.Goe.FlatTransfer
