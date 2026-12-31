/-
Le Chen. T:sh-order. Spatial moments of the supported square, V1 of P:sh-variance.
Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Sh.ColumnOrderTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh

open Graphical

universe u

namespace AnchorMoment

/-- Sites occupied at backward age r by a path from zero within h of
the flat optimum. A ring at the physical cut s belongs to the continuation. -/
def sites (n : Counts) (t r : Time) (h : ℝ) : Set ℤ :=
  let s := t - r
  {i | ((AnchorTest.free n t 0 - h : ℝ) : WithBot ℝ) ≤
    best 1 n full s t i 0 + (AnchorTest.free n s i : WithBot ℝ)}

/-- N_r(h) counts each site once, including ties. The moment clause
also requires almost sure finiteness of the set. -/
def count (n : Counts) (t r : Time) (h : ℝ) : ℕ :=
  (sites n t r h).ncard

end AnchorMoment

/-- E:sh-variance-1, first line. Flat anchors in units of two cells. -/
def AnchorFlatMoments (C : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      let X := fun ω => anchorScore N t 0 n ω - anchorScore N t 0 0 ω
      MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ C q * √(n : ℝ)

/-- E:sh-variance-1, second line, for every pinned law supplied at
slope zero by E3. Its lower constant is independent of the order. -/
def AnchorProfileMoments (c : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ ν : Measure (Profile ℝ), AnchorAttains.{u} 0 ν → CommonPast.{u} 0 ν →
    ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n →
      let Y := fun p : Profile ℝ => p n
      let m := ∫ p, |Y p| ∂ν
      let L := lpNorm Y (ENNReal.ofReal q) ν
      MemLp Y (ENNReal.ofReal q) ν ∧ c * √(n : ℝ) ≤ m ∧ m ≤ L ∧ L ≤ C q * √(n : ℝ)

/-- E:sh-variance-2 at every cut. No upper bound on the remaining
time t − r in terms of the allowance h. -/
def AnchorCountMoments (lam : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t r : Time, r ≤ t → ∀ h : ℝ, 1 ≤ h →
      let Z := fun ω => AnchorMoment.count (N ω) t r h
      (∀ᵐ ω ∂P, (AnchorMoment.sites (N ω) t r h).Finite) ∧ AEMeasurable Z P ∧
      Integrable (fun ω => (Z ω : ℝ) ^ q) P ∧
      (∫ ω, (Z ω : ℝ) ^ q ∂P) ≤ C q * Real.exp (C q * h ^ (1 - lam))

/-- **V1 of P:sh-variance.** One choice of constants for all three
estimates. The distance-one consequence is also given in W10's form. -/
def AnchorSpatialMoments : Prop :=
  (∃ (c lam : ℝ) (C : ℝ → ℝ), 0 < c ∧ 0 < lam ∧ lam < 1 ∧ (∀ q, 1 ≤ q → 0 < C q) ∧
    AnchorFlatMoments.{u} C ∧ AnchorProfileMoments.{u} c C ∧ AnchorCountMoments.{u} lam C) ∧
  AnchorStep.{u}

end TetrominoDeposition.Sh
