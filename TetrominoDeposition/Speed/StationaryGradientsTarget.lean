/-
Le Chen. Stationary gradients and the speed at a sticky slope (L:power-invariant), with the
contraction of its proof exposed. Book, Chapter 14. Sticky units of `Ages.Diagram`.
-/
module

public import TetrominoDeposition.Speed.ProfileDynamics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Speed

open Graphical Ages

/-- (a) E:power-gradient: the first moment of the gradient at a bond. -/
def GradientMoment.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (u t : ℝ), 0 ≤ t →
    Integrable (X.gradient 0 t u 0) X.law ∧
    (∫ ω, |X.gradient 0 t u 0 ω - u| ∂X.law) ≤ 4 * X.speed u + 2 * |u|

/-- (b1) Two jointly stationary gradient fields on common fresh clocks: the
mean absolute gradient difference at a bond is finite and cannot increase. -/
def GradientContraction.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω)
    (ρ : Measure (Profile ℝ × Profile ℝ)) [IsProbabilityMeasure ρ], JointlyStationary ρ →
    let D := fun (t : ℝ) (z : (Profile ℝ × Profile ℝ) × Ω) =>
      |grad (X.evolve t z.1.1 z.2) 0 - grad (X.evolve t z.1.2 z.2) 0|
    (∀ t : ℝ, 0 ≤ t → Integrable (D t) (ρ.prod X.law)) ∧
    AntitoneOn (fun t => ∫ z, D t z ∂ρ.prod X.law) (Ici 0)

/-- (b2) The same comparison for two ages on the same clocks, in the form of
`Diagram.GradientInput`: a common extension cannot increase the distance. -/
def AgeContraction.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (u T t s : ℝ),
    0 ≤ T → T ≤ t → 0 ≤ s →
    Integrable (X.gradient 0 t u 0) X.law ∧ Integrable (X.gradient (t-T) T u 0) X.law ∧
    X.ageDistance u (t+s) (T+s) ≤ X.ageDistance u t T

/-- (c) The gradient laws averaged over ages in [0,T] are tight on each finite
set. The level depends only on the fraction, slope, set and ε. -/
def AverageTight.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (u : ℝ) (J : Finset ℤ) (ε : ℝ), 0 < ε →
    ∃ K : ℝ, ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω), X.α = α →
      ∀ T : ℝ, 0 < T →
        let f := fun t : ℝ => (X.law {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|}).toReal
        IntegrableOn f (Icc 0 T) ∧ (∫ t in Icc 0 T, f t) / T ≤ ε

/-- (d) A local limit exists at every slope. At a slope interior to no affine
interval of the speed, every local limit is stationary and invariant, has mean
gradient u and mean gain `t * X.speed u`, and satisfies E:power-spatial-mean. -/
def LocalLimits.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ),
    (∃ ν, SlopeLimit X u ν) ∧
    (NotInteriorAffine X.speed u →
      ∀ ν, SlopeLimit X u ν → SlopeInvariant X u ν ∧ SpatialMean ν)

/-- Obligation: at slope zero the new notions are the ones. -/
def SlopeZeroReduction.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (ν : Measure (Profile ℝ)),
    (SlopeLimit X 0 ν ↔ X.FlatLimit ν) ∧ (SlopeInvariant X 0 ν ↔ X.Invariant ν)

/-- L:power-invariant (Chapter 14) with the contraction. -/
def StationaryGradients.{v} : Prop :=
  GradientMoment.{v} ∧ GradientContraction.{v} ∧ AgeContraction.{v} ∧
    AverageTight.{v} ∧ LocalLimits.{v} ∧ SlopeZeroReduction.{v}

end TetrominoDeposition.Speed
