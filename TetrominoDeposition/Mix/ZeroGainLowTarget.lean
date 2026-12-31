/-
Le Chen. Statement only. The mean gain under a local limit at fraction zero is at least t E
g(v+A), where A is the spatial average of the profile. Together with `limit_gain` and the loss
of gradient in the limit this gives A = 0. Book, Chapter 14, proof of L:power-invariant, the
identification of the slope.
-/
module

public import TetrominoDeposition.Mix.ZeroGain
public import TetrominoDeposition.Mix.ZeroAverage

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Speed ZeroScore

universe u

/-- **The gain from a profile with a slope.** The hypotheses on A are the conclusions of
`limit_average`. No use of `NotInteriorAffine`. -/
def AverageGain : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (W : S → Noise), BrownianClocks P N W →
    ∀ g : ℝ → ℝ, IsSpeed 0 g → ∀ (v : ℝ) (μ : Measure (Profile ℝ)), SlopeLimit P N W v μ →
    ∀ A : Profile ℝ → ℝ, Integrable A μ → (A ∘ shiftMap) =ᵐ[μ] A →
      Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p n - p 0) - A p| ∂μ) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => ∫ p, |(n:ℝ)⁻¹ * (p 0 - p (-(n:ℤ))) - A p| ∂μ) atTop (𝓝 0) →
      Integrable (fun p => g (v + A p)) μ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i : ℤ, t * ∫ p, g (v + A p) ∂μ ≤
        ∫ z, (evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i) ∂μ.prod P

end TetrominoDeposition.Mix.ZeroRays
