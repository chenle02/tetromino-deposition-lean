/-
Le Chen. T:goe-flat and C:goe-variance on sample spaces in Type u.
-/
module

public import TetrominoDeposition.Goe.UniverseTarget
public import TetrominoDeposition.Goe.UniverseTransfer
import TetrominoDeposition.Goe.ConstantsClosure
import TetrominoDeposition.Goe.FlatLawClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Goe

open scoped NNReal

universe u

/-- The constants from the book in universe zero witness the three hypotheses
simultaneously on all marked clock spaces of the chosen universe. -/
public theorem flatParametersAt (α : unitInterval) (hα : 0 < (α : ℝ)) :
    ∃ (v : ℝ → ℝ) (D : ℝ≥0) (Λ : ℝ),
      0 < D ∧ 0 < Λ ∧
      (Mix.PhysicalSpeed.{0} α v ∧ StepVarianceAt.{0} α D ∧ ResponseAt.{0} α D Λ) ∧
      Mix.PhysicalSpeed.{u} α v ∧ StepVarianceAt.{u} α D ∧ ResponseAt.{u} α D Λ := by
  obtain ⟨-, v, _, σ, hσ, D, Λ, prof, -, -, step, hD, resp, hΛ, speed, -⟩ :=
    bookConstants α hα
  have hd : StepVarianceAt.{0} α D := ⟨σ, hσ, prof, step⟩
  exact ⟨v, D, Λ, hD, hΛ, ⟨speed, hd, resp⟩, flatParametersTransfer speed hd resp⟩

/-- One probability law witnesses the flat limit and its variance. -/
public theorem flatLawAndVariance : FlatLawAndVarianceTarget.{u} :=
  flatLawAndVarianceTransfer flatLawAndVarianceZero

/-- T:goe-flat on every marked clock space in the given universe. -/
public theorem flatLaw : FlatLawTarget.{u} := by
  obtain ⟨ρ, hρ, goe, flat, _⟩ := flatLawAndVariance.{u}
  exact ⟨ρ, hρ, goe, flat⟩

end TetrominoDeposition.Goe
