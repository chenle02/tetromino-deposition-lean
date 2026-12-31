/-
Le Chen. Strict drop of the inverse scale at a fixed multiple. Book, Chapter 16
(P:tt-ratios, E:tt-change-cost and the contradiction). Finite argument.
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinementTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

/-- The strict drop premise of PhysicalScaleDrop on the same real scale B.
One multiple J, contraction θ and threshold T work for all real s ≥ T.
The conclusion is independent of any realization of the marked clocks. -/
def PhysicalStrictDrop : Prop :=
  PhysicalModulus.{u} →
  ∀ (α : unitInterval), 0 < (α : ℝ) → ∀ (v B : ℝ → ℝ),
    PhysicalScaleProps v B →
    FixedTailBounds.{u} α v B →
    ScaleShortfallInput.{u} α v B →
    FlatSpatialMoments.{u} α →
    ∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s)

end TetrominoDeposition.Cell
