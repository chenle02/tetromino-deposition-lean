/-
Le Chen. T:sh-order. Stationary gradients of the square anchors and the affine
intervals of their speed, part E2 of P:sh-equilibrium. Book, Chapter 20, proof. Statement
only.
-/
module

public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import TetrominoDeposition.Speed.StrictNearZeroTarget
public import TetrominoDeposition.Speed.ProfileDynamics

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh

open Graphical Ages Speed

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- w_t^e(i) = ξ_t^e(i+1) - ξ_t^e(i), from the line of slope e. -/
def anchorBond (N : Ω → Counts) (t : Time) (e : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  grad (xi 1 (N ω) t e) i

/-- The law ν of a profile pinned at zero attains the slope e. Its gradients are stationary in
space, integrable and invariant in time under independent clocks, and their block averages
converge to e in L¹. The slope is not removed from the profile. -/
def AnchorAttains (e : ℝ) (ν : Measure (Profile ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, p 0 = 0) ∧
  (∀ d : ℤ, HasLaw (fun p => repin (shift d p)) ν ν) ∧
  (∀ i : ℤ, Integrable (fun p => p i) ν) ∧
  Tendsto (fun n : ℕ => ∫ p, |p n / n - e| ∂ν) atTop (𝓝 0) ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ t : Time,
      HasLaw (fun z : Profile ℝ × Ω => repin (run 1 (N z.2) full 0 z.1 t)) ν (ν.prod P)

/-- From the pinned profile of law ν and independent clocks the mean gain at each site in time s
is s r. -/
def AnchorGain (r : ℝ) (ν : Measure (Profile ℝ)) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (s : Time) (i : ℤ),
      let G := fun z : Profile ℝ × Ω => run 1 (N z.2) full 0 z.1 s i - z.1 i
      Integrable G (ν.prod P) ∧ ∫ z, G z ∂ν.prod P = s * r

/-- The first part of E2, with the speed g of the anchors. The law at a slope is chosen before
the clocks. Zero is interior to no affine interval, so a law attains it. -/
def AnchorAttained : Prop :=
  ∃ g : ℝ → ℝ,
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = g) ∧
    AffineRays g ∧ NotInteriorAffine g 0 ∧
    ∀ e : ℝ, NotInteriorAffine g e →
      ∃ ν : Measure (Profile ℝ), AnchorAttains.{u} e ν ∧ AnchorGain.{u} (g e) ν

/-- Two profiles with jointly stationary integrable gradients, independent of common clocks. The
mean absolute difference of their gradients at a bond is finite and cannot increase. -/
def AnchorContraction : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (π : Measure (Profile ℝ × Profile ℝ)) [IsProbabilityMeasure π],
      JointlyStationary π →
      let D := fun (t : Time) (z : (Profile ℝ × Profile ℝ) × Ω) =>
        |grad (run 1 (N z.2) full 0 z.1.1 t) 0 - grad (run 1 (N z.2) full 0 z.1.2 t) 0|
      (∀ t : Time, Integrable (D t) (π.prod P)) ∧ Antitone fun t => ∫ z, D t z ∂π.prod P

/-- E|w_t^e(0) - e| ≤ 4 g(e) + 2|e| at every age and slope. -/
def AnchorBondMoment : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (t : Time) (e : ℝ),
      Integrable (anchorBond N t e 0) P ∧
      ∫ ω, |anchorBond N t e 0 ω - e| ∂P ≤ 4 * anchorSpeed P N e + 2 * |e|

/-- **E2 of P:sh-equilibrium.** -/
def AnchorEquilibrium : Prop :=
  AnchorAttained.{u} ∧ AnchorContraction.{u} ∧ AnchorBondMoment.{u}

end TetrominoDeposition.Sh
