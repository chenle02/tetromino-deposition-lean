/-
Le Chen. U7 candidate, L:goe-drift, Chapter 18. The joint limit underlying CM2, before passage
to moments.
-/
module

public import TetrominoDeposition.Goe.CandidateMeanTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe.FlatTransfer

/-- CM2a. Same moving cuts and hypotheses as CM2. Both coordinates
are divided by the height scale and use the same input trajectory. -/
def JointGainConvergence : Prop :=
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
      TendstoInDistribution
        (fun j w => (X.gain (m j) 0 w / n j ^ (1 / 3 : ℝ),
          Endgame.deltaWalk (r j) w.2 / n j ^ (1 / 3 : ℝ))) atTop
        (fun w : Ω × S => (forward (step h (K w.1)) (B w.2) 0, B w.2 L - B w.2 (-L)))
        (fun _ => μ.prod ν) (P.prod Q)

/-- CM2b. Pass to the covariance of the first coordinate with the
square of the second using the local gain and Gaussian moments. -/
def JointToCovariance : Prop := JointGainConvergence → CovarianceConvergence

end TetrominoDeposition.Goe.FlatTransfer
