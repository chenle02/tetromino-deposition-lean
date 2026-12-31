/-
Le Chen. Physical bond comparisons with common recent clocks. A06, Chapter 15.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Cell.StationaryPhysicalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

/-- For two flat starts the younger window is the last r units of the
older window. For a flat limit the comparison uses fresh clocks on the
first factor and that same physical law on the second factor. -/
def RecentClocks (α : unitInterval) (B : ℝ → ℝ) : Prop :=
  ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧
    Ages.AtFraction.{u} α fun X =>
      let F := fun ω => scores (X.N ω) (marks (X.B ω))
      (∀ (t r : Time), r₀ ≤ (r : ℝ) → r ≤ t → ∀ i : ℤ,
        let G := fun ω => bond (F ω) (initialWindow t) 0 i
        let H := fun ω => bond (F ω) (moveWindow (t-r) (initialWindow r)) 0 i
        Integrable G X.law ∧ Integrable H X.law ∧
          (∫ ω, |G ω - H ω| ∂X.law) ≤ C / B r) ∧
      ∀ ν : Measure (Profile ℝ), X.FlatLimit ν → X.Invariant ν →
        let σ := physicalLaw X ν
        IsProbabilityMeasure σ ∧
        ∀ r : Time, r₀ ≤ (r : ℝ) →
          let Y := fun p : _ × Profile ℝ =>
            Ages.repin (fun j => height (X.N p.1) (X.B p.1) r j p.2)
          HasLaw Y σ (X.law.prod σ) ∧ ∀ i : ℤ,
            let G := fun p => Y p (i+1) - Y p i
            let H := fun p : _ × Profile ℝ => bond (F p.1) (initialWindow r) 0 i
            Integrable G (X.law.prod σ) ∧ Integrable H (X.law.prod σ) ∧
              (∫ p, |G p - H p| ∂X.law.prod σ) ≤ C / B r

/-- B08 supplies the lower power ratio on this same inverse scale. -/
def RecentClocksSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ a ∈ Ioc (0 : ℝ) (1/4),
    ∀ γ : ℝ, 0 < γ → Ages.AgeInput.{u} α a γ →
    ∀ v B : ℝ → ℝ, PhysicalScaleProps v B → DirectionBounds.{u} α v B →
    (∃ p c t₀ : ℝ, 0 < p ∧ 0 < c ∧ 1 ≤ t₀ ∧
      ∀ s t : ℝ, t₀ ≤ s → s ≤ t → c * (t / s) ^ p ≤ B t / B s) →
    RecentClocks.{u} α B

end TetrominoDeposition.Cell
