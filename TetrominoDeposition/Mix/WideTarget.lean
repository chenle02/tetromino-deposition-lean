/-
Le Chen. A conclusion of unit C10 of plan (c) that unit D6 uses, statement only: the diameter
part of L:mix-a52 for a fixed number M of panels, with constants common to all fractions 0 < α
≤ 1. This file belongs to the owner of C10. The power case is in `Mix/DiameterTarget.lean`.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Shells.Events

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Shells

/-- **L:mix-a52**, the diameter for a fixed integer M. Pairs of ends within K A² of a site y have,
at any prices independent of the clocks, contenders at tolerance M^(-1/2) A that are at most ρ A²
apart on all layers, except with probability δ. This holds for each M from M₀ on, from an age that
depends on M. All these numbers come before the space. -/
def UniformWide.{v} : Prop :=
  ∀ K ρ δ : ℝ, 1 ≤ K → 0 < ρ → 0 < δ → ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
    ∃ t₁ : ℝ, 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
        ∀ (a : ℝ) (y : ℤ) (m : ℕ) (ends : Fin m → ℤ × ℤ),
          (∀ i, (ends i).1 ∈ siteWindow y (K * A ^ 2) ∧ (ends i).2 ∈ siteWindow y (K * A ^ 2)) →
            Diameter.Uniform (filmLaw X) δ
              (Diameter.Wide a (t / X.α) ((M:ℝ) ^ (-(1:ℝ)/2) * (A / X.d)) (ρ * A ^ 2) (.pairs ends))

end TetrominoDeposition.Mix
