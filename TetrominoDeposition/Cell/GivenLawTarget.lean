/-
Le Chen. The two profiles for the given stationary law. Book, Chapter 15
(L:fixed-two-profiles, E:fixed-profiles), as used in Chapter 16 (P:tt-subtract).
-/
module

public import TetrominoDeposition.Cell.TwoProfilesTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame Shells.Variables

universe u

/-- The last clause of `TwoProfileBounds` for a law σ named by the caller: the
profile drawn from σ and flat data, on the same clocks, differ in gradient at
each bond by at most C/B(t) in first mean. C and t₀ precede the clock space. -/
def GivenProfileGradient (α : unitInterval) (B : ℝ → ℝ) (σ : Measure (Profile ℝ)) : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, t₀ ≤ (t:ℝ) →
        let G := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i p.2
        let H := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i 0
        ∀ i : ℤ,
          let Z := fun p => (G (i+1) p - G i p) - (H (i+1) p - H i p)
          Integrable Z (P.prod σ) ∧ (∫ p, |Z p| ∂P.prod σ) ≤ C / B t

/-- E:fixed-profiles for the law given in `StationaryRoughness`, under the
hypotheses of `TwoProfilesSupply`. -/
def GivenLawSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (S : Scales) (v : ℝ → ℝ) (σ : Measure (Profile ℝ)),
    (∀ t, 0 < t → t * kappa v (1 / S.B t) = S.B t) → Tendsto S.B atTop atTop →
    PhysicalPathTest.{u} α → DirectionBounds.{u} α v S.B →
    StationaryRoughness.{u} α (v 0) σ →
    GivenProfileGradient.{u} α S.B σ

end TetrominoDeposition.Cell
