/-
Le Chen. S1 stage 2: Scales assembly from the strict drop at a multiple and stage-1 ratios.
Book, Chapter 16 (strict drop producer separate).
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- S1 stage 2: conditional on the strict drop u(J s) ≤ θ u(s) with u(s) = B(s)^2/s
for all sufficiently large real s (written as an explicit threshold T), and the stage-1
inputs on the same α, v, B, produce S : Shells.Variables.Scales with S.B = B and S.Physical v.
The strict drop producer itself is separate and not assumed here. -/
def PhysicalScaleDrop : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (v B : ℝ → ℝ),
    PhysicalScaleProps v B →
    FixedTailBounds.{u} α v B →
    ScaleShortfallInput.{u} α v B →
    (∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s)) →
    ∃ S : Shells.Variables.Scales, S.B = B ∧ S.Physical v

end TetrominoDeposition.Cell
