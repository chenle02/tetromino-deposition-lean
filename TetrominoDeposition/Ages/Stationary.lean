/-
Le Chen. A flat time-average limit, its evolution and the range of all flat winners. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Scales
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ages

open Graphical

open scoped Topology

def repin (P : Profile ℝ) (i : ℤ) := P i - P 0

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- A subsequential local limit of the time averages of the flat output,
pinned at zero. Local continuous tests of the pinned heights are equivalent
to local continuous tests of the gradients. -/
def FlatLimit (ν : Measure (Profile ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ P ∂ν, P 0 = 0) ∧
  ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧ Tendsto T atTop atTop ∧
    ∀ F : Profile ℝ → ℝ, Continuous F →
    (∃ M : ℝ, ∀ P, |F P| ≤ M) →
    (∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → F P = F Q) →
    let f := fun t => ∫ ω, F (repin (fun i => X.score 0 t 0 i ω)) ∂X.law
    (∀ n, IntegrableOn f (Icc 0 (T n))) ∧
    Tendsto (fun n => (∫ t in Icc 0 (T n), f t) / T n) atTop (𝓝 (∫ P, F P ∂ν))

def current (t : ℝ) (i : ℤ) (z : Profile ℝ × Ω) : ℝ :=
  X.evolve t z.1 z.2 i - z.1 i - t * X.speed 0

/-- Prior limit theorem. Freshness is built into the product law.
Only the law of the evolved profile is recentered. -/
def Invariant (ν : Measure (Profile ℝ)) : Prop :=
  (∀ i : ℤ, Integrable (fun P => P i) ν ∧ (∫ P, P i ∂ν) = 0 ∧
    HasLaw (fun P => repin (shift i P)) ν ν) ∧
  ∀ t : ℝ, 0 ≤ t →
    HasLaw (fun z : Profile ℝ × Ω => repin (X.evolve t z.1 z.2)) ν (ν.prod X.law) ∧
    ∀ i, Integrable (X.current t i) (ν.prod X.law) ∧
      (∫ z, X.current t i z ∂ν.prod X.law) = 0

def StationaryInput : Prop :=
  (∃ ν, X.FlatLimit ν) ∧ ∀ ν, X.FlatLimit ν → X.Invariant ν

/-- A flat maximizing path going through a distant site at any real cut.
A tie is included whenever the two best pieces realize the full score. -/
def leaves (t R : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Icc 0 t, ∃ (i : ℤ) (q : ℝ), R < |(i : ℝ)| ∧
    X.HasScore s (t-s) 0 i 0 ω q ∧ X.score 0 s 0 i ω + q = X.score 0 t 0 0 ω}

def StationaryBounds (cap c C : ℝ) : Prop :=
  (∀ t : ℝ, 1 ≤ t → ∀ z : ℝ, 1 ≤ z →
    X.law.real (X.leaves t (C*z*X.width 0 (1/8) cap t)) ≤ C * Real.exp (-c*z)) ∧
  ∀ ν, X.FlatLimit ν →
    (∀ t ∈ Ico (0 : ℝ) 1, (∫ z, |X.current t 0 z| ∂ν.prod X.law) ≤ C) ∧
    ∀ t : ℝ, 1 ≤ t →
      let B := X.envelope 0 (1/8) t
      let h := X.slope 0 (1/8) cap t
      (∀ m : ℤ, (∫ P, |P m| ∂ν) ≤ C * (B + |(m : ℝ)| * h)) ∧
      (∫ z, |X.current t 0 z| ∂ν.prod X.law) ≤ C*B ∧
      (∫ z, |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 -
        X.gradient 0 t 0 0 z.2| ∂ν.prod X.law) ≤ C*h

end Diagram

end TetrominoDeposition.Ages
