/-
Le Chen. T:sh-order, I3. Small tilts of the upright bar, L:sh-i3: the power bound for the
score, strict convexity near zero, the gradient tail and the limit from a common past. Book,
Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightEquilibriumTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Sh.Upright.Tilts

open Graphical Speed

universe u

/-- E|F_t(u,0) - t g(u)| ≤ C t^(1/2-γ) for |u| ≤ U/4 and t ≥ 1. The constants are chosen before
the clocks, the age and the slope. -/
def MeanPower : Prop :=
  ∃ γ U C : ℝ, 0 < γ ∧ γ < 1 / 4 ∧ 0 < U ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 1 ≤ t → ∀ e : ℝ, |e| ≤ U / 4 →
        Integrable (field N t e 0) P ∧
        ∫ ω, |field N t e 0 ω - t * Growth.speed P N e| ∂P ≤ C * (t : ℝ) ^ (1 / 2 - γ)

/-- On [-4a,4a] the function g is strictly convex with a derivative that is Hölder of order β. -/
def StrictHolder (g : ℝ → ℝ) (a β C : ℝ) : Prop :=
  StrictConvexOn ℝ (Icc (-(4 * a)) (4 * a)) g ∧
  ∃ g' : ℝ → ℝ, (∀ x ∈ Icc (-(4 * a)) (4 * a), HasDerivAt g (g' x) x) ∧
    ∀ x ∈ Icc (-(4 * a)) (4 * a), ∀ y ∈ Icc (-(4 * a)) (4 * a),
      |g' x - g' y| ≤ C * |x - y| ^ β

/-- The gradients from the line of slope e and from an independent pinned profile of law ν, on
the same clocks, approach each other at every bond in every finite norm. If ν attains e, the
second field is the stationary one read at age t. -/
def CommonPast (e : ℝ) (ν : Measure (Profile ℝ)) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ∞ → ∀ i : ℤ,
      let D := fun (t : Time) (z : Profile ℝ × Ω) =>
        Equilibrium.bond N t e i z.2 - grad (run (3/4) (N z.2) full 0 z.1 t) i
      (∀ t, MemLp (D t) q (ν.prod P)) ∧ Tendsto (fun t => eLpNorm (D t) q (ν.prod P)) atTop (𝓝 0)

/-- The speed near zero, the exponential tail of the gradients at every age and site, and the
limit from the common past, all on the same radius a. -/
def NearZero : Prop :=
  ∃ (a β C c : ℝ) (g : ℝ → ℝ), 0 < a ∧ 0 < β ∧ 0 < C ∧ 0 < c ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Growth.speed P N = g ∧
        ∀ (t : Time) (i : ℤ) (e x : ℝ), |e| ≤ a → 1 ≤ x →
          P.real {ω | x < |Equilibrium.bond N t e i ω|} ≤ C * Real.exp (-(c * x))) ∧
    StrictHolder g a β C ∧
    ∀ e : ℝ, |e| ≤ a → ∃ ν : Measure (Profile ℝ),
      Equilibrium.Attains.{u} e ν ∧ Equilibrium.Gain.{u} (g e) ν ∧ CommonPast.{u} e ν

end TetrominoDeposition.Sh.Upright.Tilts

namespace TetrominoDeposition.Sh

/-- **I3a**, the last clause of L:sh-i3. Its proof takes the common chord. -/
def UprightMeanPower.{u} : Prop := Upright.Tilts.MeanPower.{u}

/-- **I3b**, the other clauses of L:sh-i3, from I1, I2 and I3a. -/
def UprightNearZero.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u}

end TetrominoDeposition.Sh
