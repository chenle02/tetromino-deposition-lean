/-
Le Chen. Gradients, tilted evolution and local limits at a sticky slope, in the vocabulary of
`Ages.Diagram`. Definitions only. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Stationary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Speed

open Graphical Ages

/-- Gradients of a profile, right minus left. -/
def grad (P : Profile ℝ) (i : ℤ) : ℝ := P (i+1) - P i

/-- The gradient pair of two profiles at each bond. -/
def gradPair (p : Profile ℝ × Profile ℝ) (i : ℤ) : ℝ × ℝ := (grad p.1 i, grad p.2 i)

/-- The slope u is interior to no interval on which g is affine. -/
def NotInteriorAffine (g : ℝ → ℝ) (u : ℝ) : Prop :=
  ¬ ∃ a b m c : ℝ, a < u ∧ u < b ∧ ∀ x ∈ Icc a b, g x = m * x + c

/-- Two profiles whose gradient fields are jointly stationary in space,
each with a finite first moment at a bond. -/
def JointlyStationary (ρ : Measure (Profile ℝ × Profile ℝ)) : Prop :=
  (∀ d : ℤ, HasLaw (fun p => shift d (gradPair p)) (ρ.map gradPair) ρ) ∧
  Integrable (fun p => grad p.1 0) ρ ∧ Integrable (fun p => grad p.2 0) ρ

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Evolve a profile given with the sticky slope u removed: put the slope back,
evolve on the clocks of `X` as `Diagram.evolve` does, and remove it again.
The result is not pinned. -/
def evolveAt (u t : ℝ) (P : Profile ℝ) (ω : Ω) (y : ℤ) : ℝ :=
  X.evolve t (fun i => P i + u * i) ω y - u * y

/-- The height gain at site i in time t, centred by `t * X.speed u`. -/
def currentAt (u t : ℝ) (i : ℤ) (z : Profile ℝ × Ω) : ℝ :=
  evolveAt X u t z.1 z.2 i - z.1 i - t * X.speed u

/-- `Diagram.FlatLimit` at the sticky slope u: a subsequential local limit of
the time averages of the straight output, slope removed and pinned at zero. -/
def SlopeLimit (u : ℝ) (ν : Measure (Profile ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ P ∂ν, P 0 = 0) ∧
  ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
    ∀ F : Profile ℝ → ℝ, Continuous F →
    (∃ M : ℝ, ∀ P, |F P| ≤ M) →
    (∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → F P = F Q) →
    let f := fun t => ∫ ω, F (repin (fun i => X.score 0 t u i ω)) ∂X.law
    (∀ n, IntegrableOn f (Icc 0 (T n))) ∧
    Tendsto (fun n => (∫ t in Icc 0 (T n), f t) / T n) atTop (𝓝 (∫ P, F P ∂ν))

/-- `Diagram.Invariant` at the sticky slope u: stationary in space with mean
gradient u (mean zero after the slope is removed), invariant under evolution
on fresh clocks, with mean height gain `t * X.speed u`. -/
def SlopeInvariant (u : ℝ) (ν : Measure (Profile ℝ)) : Prop :=
  (∀ i : ℤ, Integrable (fun P => P i) ν ∧ (∫ P, P i ∂ν) = 0 ∧
    HasLaw (fun P => repin (shift i P)) ν ν) ∧
  ∀ t : ℝ, 0 ≤ t →
    HasLaw (fun z : Profile ℝ × Ω => repin (evolveAt X u t z.1 z.2)) ν (ν.prod X.law) ∧
    ∀ i, Integrable (currentAt X u t i) (ν.prod X.law) ∧
      (∫ z, currentAt X u t i z ∂ν.prod X.law) = 0

/-- E:power-spatial-mean for a law of profiles with the slope removed. -/
def SpatialMean (ν : Measure (Profile ℝ)) : Prop :=
  (∀ m : ℕ, Integrable (fun P => ⨆ j : Finset.Icc (-(m:ℤ)) m, |P j|) ν) ∧
  Tendsto (fun m : ℕ => (∫ P, ⨆ j : Finset.Icc (-(m:ℤ)) m, |P j| ∂ν) / m)
    atTop (𝓝 0)

end TetrominoDeposition.Speed
