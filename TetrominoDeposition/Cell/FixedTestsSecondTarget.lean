/-
Le Chen. The comparison D ≤ K₀·B of the first allowance with the scale. Book, Chapter 15
(proof of L:fixed-penalty, "The mean" and "The fluctuations"), with E:fixed-meet-lower
(Chapter 15) at every age. Second part of FixedTests; with `FixedTestsFirst` it gives
`Cell.FixedTests α B`.
-/
module

public import TetrominoDeposition.Cell.FixedTestsTarget
public import TetrominoDeposition.Cell.TwoProfilesTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Endgame Shells.Variables

universe u

/-- E:fixed-meet-lower at every age s and distance m ≥ 1, flat start. The common-start event E_m is
replaced by its consequence: a winner to 0 or a winner to m starts more than (m − 1)/2 away (ties
included, as in `missed`). Named input, proved in Cell/FixedMeetLower/Closure.lean. The book proves
it from L:power-disjoint. Only claimed when the three integrals are genuine. -/
def FixedMeetLower (α : unitInterval) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
    ∀ (s : Time) (m : ℕ), 1 ≤ m →
      let H := fun (y : ℤ) (ω : Ω) => height (N ω) (M ω) s y 0
      let p := fun z : ℝ => P.real {ω | z < H 0 ω}
      Integrable (H 0) P → Integrable (H m) P →
      Integrable (fun z => Real.sqrt (p z * (1 - p z))) →
        (∫ ω, |H 0 ω - ∫ ω', H 0 ω' ∂P| ∂P) - (∫ ω, |H m ω - H 0 ω| ∂P) ≤
          2 * (∫ z, Real.sqrt (p z * (1 - p z))) *
            Real.sqrt (P.real {ω | missed .start 0 (((m:ℝ) - 1)/2) (N ω) (M ω) s 0} +
              P.real {ω | missed .start m (((m:ℝ) - 1)/2) (N ω) (M ω) s 0})

/-- Second part of FixedTests (Chapter 15). Under the hypotheses of `FixedTestsFirst`, the
zero-slope allowance estimates, the meeting bound and the stationary profile with mean current
v(0), the first allowance is at most K₀·B(t) for large t, with K₀ and t₁ before the space. -/
def FixedTestsSecond : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FlatSpatialMoments.{u} α → CenteredScores.{u} α →
  PhysicalAllowance.{u} α → FixedMeetLower.{u} α →
  ∀ v B : ℝ → ℝ,
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      velocity P N (marks ∘ M) = v) →
    (∀ t : ℝ, 0 < t → 0 < B t) → (∀ t : ℝ, 0 < t → t * kappa v (1 / B t) = B t) →
    Filter.Tendsto B Filter.atTop Filter.atTop →
    ∀ σ : Measure (Profile ℝ), StationaryRoughness.{u} α (v 0) σ →
    ∃ K₀ t₁ : ℝ, 1 ≤ K₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        ∀ t : Time, t₁ ≤ (t:ℝ) → firstAllowance P N M (v 0) B t ≤ K₀ * B t

end TetrominoDeposition.Cell
