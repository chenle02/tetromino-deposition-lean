/-
Le Chen. IV.1(1). A square return with a prescribed gain. Book, Chapters 16 and 20.
Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Target
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical Shells
open Variables (Scales)
open Refill (cost)

universe u

/-- The square version of L:tt-return. The path may wander arbitrarily far.
Both ends are at the given integer site. Every decision earns one. -/
def SquareReturn : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      ∀ H : ℝ, 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ S.t₀ ≤ t₁ ∧
        ∀ t : ℝ, t₁ ≤ t → ∀ a : ℝ, ∀ z : ℤ,
          p ≤ (P.prod P).real {w | ∃ h : History,
            Endpoints (Prod.map f f w) none (before a) (before (a+t)) z z h ∧
              cost (g 0) h ≤ -(H*S.B t)}

/-- Join the two outer quarters and confine the three pieces of the path. -/
def FromReturn : Prop :=
  AnchorSlabCosts.{u} → SquareReturn.{u} → UnitGain.{u}

end TetrominoDeposition.Sh.Crossing.Confined
