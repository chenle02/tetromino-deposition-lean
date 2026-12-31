/-
Le Chen. The two profiles: stationary and flat data on the same clocks. Book, Chapter 15
(L:fixed-two-profiles, E:fixed-profiles) and Chapter 15 (P:fixed-stationary, E:fixed-rough).
-/
module

public import TetrominoDeposition.Cell.FixedVarianceTarget
public import TetrominoDeposition.Ages.Stationary
public import TetrominoDeposition.Cell.SpatialOscillationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame Shells.Variables

universe u

/-- P:fixed-stationary, only as used by L:fixed-two-profiles. The law σ
of the pinned stationary profile in physical units. It is the same on
every marked clock space: it is chosen before the space. Lower and second
moment roughness is E:fixed-rough at q = 1, 2. The moments of all orders
p ≥ 4 are in the form of `SpatialMoments`, as for flat data. The last clause
is invariance under evolution on the clocks and the mean current. -/
def StationaryRoughness (α : unitInterval) (v₀ : ℝ) (σ : Measure (Profile ℝ)) : Prop :=
  IsProbabilityMeasure σ ∧ (∀ᵐ X ∂σ, X 0 = 0) ∧
  (∀ i : ℤ, HasLaw (fun X => Ages.repin (shift i X)) σ σ) ∧
  (∀ i : ℤ, Integrable (fun X => X i) σ ∧ (∫ X, X i ∂σ) = 0) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    Integrable (fun X => X n ^ 2) σ ∧
    c * Real.sqrt n ≤ (∫ X, |X n| ∂σ) ∧ (∫ X, X n ^ 2 ∂σ) ≤ C * n) ∧
  (∃ K : ℕ → ℝ, SpatialMoments σ id K) ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M → ∀ t : Time,
    HasLaw (fun p : Ω × Profile ℝ =>
      Ages.repin (fun i => height (N p.1) (M p.1) t i p.2)) σ (P.prod σ) ∧
    ∀ i : ℤ, Integrable (fun p : Ω × Profile ℝ =>
        height (N p.1) (M p.1) t i p.2 - p.2 i) (P.prod σ) ∧
      (∫ p, (height (N p.1) (M p.1) t i p.2 - p.2 i) ∂P.prod σ) = (t:ℝ) * v₀

/-- L:fixed-two-profiles, with E:fixed-rough for the first clause.
The scale satisfies the inverse identity E:fixed-inverse and diverges.
The witness law is the given σ, so it precedes the clock space. -/
def TwoProfilesSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (S : Scales) (v : ℝ → ℝ) (σ : Measure (Profile ℝ)),
    (∀ t, 0 < t → t * kappa v (1 / S.B t) = S.B t) → Tendsto S.B atTop atTop →
    PhysicalPathTest.{u} α → DirectionBounds.{u} α v S.B →
    StationaryRoughness.{u} α (v 0) σ →
    TwoProfileBounds.{u} α S.B

end TetrominoDeposition.Cell
