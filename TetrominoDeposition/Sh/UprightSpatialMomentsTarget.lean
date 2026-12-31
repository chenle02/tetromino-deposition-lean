/-
Le Chen. T:sh-order, I8. Spatial moments of the upright bar, L:sh-i8: positions, flat
increments and the stationary profile. Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightLowerTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.Upright.Spatial

open Graphical

universe u

/-- Sites at backward age r on paths from the output zero that score at least F_t(0) - h. The
path to i uses the clocks on (t-r,t] and its continuation those on (0,t-r]. -/
def sites (n : Counts) (t r : Time) (h : ℝ) : Set ℤ :=
  let F := fun (s : Time) (i : ℤ) => score (3/4) n full i (Cell.initialWindow s) .output 0
  {i | ((F t 0 - h : ℝ) : WithBot ℝ) ≤
    best (3/4) n full (t - r) t i 0 + (F (t - r) i : WithBot ℝ)}

/-- N_r(h). Each site counts once. The moment clause also gives finiteness of the set. -/
def count (n : Counts) (t r : Time) (h : ℝ) : ℕ := (sites n t r h).ncard

/-- E:sh-variance-2 for the bar, at every age r in [0,t]. The saving is the same at all orders. -/
def Positions : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t r : Time, r ≤ t → ∀ h : ℝ, 1 ≤ h →
        let Z := fun ω => count (N ω) t r h
        (∀ᵐ ω ∂P, (sites (N ω) t r h).Finite) ∧ AEMeasurable Z P ∧
        Integrable (fun ω => (Z ω : ℝ) ^ p) P ∧
        (∫ ω, (Z ω : ℝ) ^ p ∂P) ≤ C * Real.exp (C * h ^ (1 - lam))

/-- c √n ≤ E|P(n)| ≤ ‖P(n)‖_p ≤ C_p √n for each pinned law of I3 at tilt zero. The constant c is
the same for all p. -/
def ProfileMoments : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ ν : Measure (Profile ℝ), Equilibrium.Attains.{u} 0 ν → Tilts.CommonPast.{u} 0 ν →
      ∀ n : ℕ, 1 ≤ n →
        let Y := fun f : Profile ℝ => f n
        let m := ∫ f, |Y f| ∂ν
        let L := lpNorm Y (ENNReal.ofReal p) ν
        MemLp Y (ENNReal.ofReal p) ν ∧ c * √(n : ℝ) ≤ m ∧ m ≤ L ∧ L ≤ C * √(n : ℝ)

end TetrominoDeposition.Sh.Upright.Spatial

namespace TetrominoDeposition.Sh

/-- **I8a**, positions, from I1 to I5. -/
def UprightPositions.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Upright.Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → UprightContactMoments.{u} →
      Upright.Spatial.Positions.{u}

end TetrominoDeposition.Sh
