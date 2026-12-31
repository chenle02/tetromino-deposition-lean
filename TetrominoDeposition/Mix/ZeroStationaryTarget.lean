/-
Le Chen. Stationary gradients and the speed at the Brownian endpoint α = 0: the evolution from
an arbitrary profile and the statement of L:power-invariant. Statement only. Book, Chapter 14,
section "Stationary gradients and the speed". At positive fractions this is
Speed/StationaryGradientsTarget.
-/
module

public import TetrominoDeposition.Mix.OrderTarget
public import TetrominoDeposition.Mix.NoiseTarget
public import TetrominoDeposition.Speed.ProfileDynamics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile)

universe u

namespace ZeroRays

/-- The heights at time t from an arbitrary profile f at time zero, in the model at α = 0: the
largest value of f at the end of a path plus the noise it collects. -/
def evolve (n : Counts) (w : Noise) (t : ℝ) (f : Profile ℝ) (y : ℤ) : ℝ :=
  sSup ((fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) '' noiseRoutes 0 n w 0 t.toNNReal y)

/-- The same for a profile p given with the slope v removed. The slope is put back, the profile
evolves, and the slope is removed again. The result is not pinned. -/
def evolveAt (n : Counts) (w : Noise) (v t : ℝ) (p : Profile ℝ) (y : ℤ) : ℝ :=
  evolve n w t (fun i => p i + v * i) y - v * y

variable {S : Type*} [MeasurableSpace S] (g : ℝ → ℝ) (P : Measure S) (N : S → Counts)
  (W : S → Noise)

/-- A subsequential local limit of the laws from the line of slope v, averaged over the age. The
profiles have the slope removed and are pinned at zero. -/
def SlopeLimit (v : ℝ) (μ : Measure (Profile ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ p ∂μ, p 0 = 0) ∧
  ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
    ∀ F : Profile ℝ → ℝ, Continuous F → (∃ M : ℝ, ∀ p, |F p| ≤ M) →
    (∃ J : Finset ℤ, ∀ p q, EqOn p q (J : Set ℤ) → F p = F q) →
    let f := fun t => ∫ ω, F (Ages.repin (evolveAt (N ω) (W ω) v t 0)) ∂P
    (∀ n, IntegrableOn f (Icc 0 (T n))) ∧
    Tendsto (fun n => (∫ t in Icc 0 (T n), f t) / T n) atTop (𝓝 (∫ p, F p ∂μ))

/-- The law μ of pinned profiles with the slope v removed is stationary in space with mean zero
and invariant under the evolution with independent clocks and noises. The mean height gain at
each site in time t is t g(v). -/
def SlopeInvariant (v : ℝ) (μ : Measure (Profile ℝ)) : Prop :=
  (∀ i : ℤ, Integrable (fun p => p i) μ ∧ (∫ p, p i ∂μ) = 0 ∧
    HasLaw (fun p => Ages.repin (Graphical.shift i p)) μ μ) ∧
  ∀ t : ℝ, 0 ≤ t →
    HasLaw (fun z : Profile ℝ × S => Ages.repin (evolveAt (N z.2) (W z.2) v t z.1)) μ (μ.prod P) ∧
    ∀ i, Integrable (fun z : Profile ℝ × S => evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i)
        (μ.prod P) ∧
      (∫ z, (evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i) ∂μ.prod P) = t * g v

end ZeroRays

open ZeroRays

/-- **L:power-invariant at α = 0.** On every realization of the model, with g its speed:
E:power-gradient at every slope and age; a local limit at every slope; and at a slope interior
to no affine interval of g, every local limit is stationary and invariant with mean gain t g(v),
and satisfies E:power-spatial-mean. -/
def ZeroStationary : Prop :=
  ∀ g : ℝ → ℝ, ScoreSpeed.{u} 0 g →
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (W : S → Noise), BrownianClocks P N W →
    (∀ v t : ℝ, 0 ≤ t → ∀ i : ℤ,
      let D := fun ω => evolveAt (N ω) (W ω) v t 0 (i + 1) - evolveAt (N ω) (W ω) v t 0 i
      Integrable D P ∧ (∫ ω, |D ω| ∂P) ≤ 4 * g v + 2 * |v|) ∧
    ∀ v : ℝ, (∃ μ, SlopeLimit P N W v μ) ∧
      (Speed.NotInteriorAffine g v →
        ∀ μ, SlopeLimit P N W v μ → SlopeInvariant g P N W v μ ∧ Speed.SpatialMean μ)

end TetrominoDeposition.Mix
