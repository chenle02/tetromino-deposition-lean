/-
Le Chen. D1–D3, the probability input for the confined return. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.PartsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical Shells
open Cell (AxisZ)
open Variables (Scales)
open Refill (cost)

universe u

/-- IV.1(1) at A = H = 1. One realization serves all ordered endpoint pairs.
The square earns one at every ordinary decision, including a move. -/
def AllPairs (S : Scales) (v D t a : ℝ) (z : ℤ) (X : AxisZ) : Prop :=
  ∀ i ∈ siteWindow z (S.W t), ∀ j ∈ siteWindow z (S.W t),
    ∃ h : History, Endpoints X none (before a) (before (a+t)) i j h ∧
      h.Confined none (siteWindow z (D*S.W t)) ∧ cost v h ≤ -S.B t

/-- Only the lower probability bound on the original pair of independent
samples. No event on the record space is supplied. -/
def UnitGain : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let f := Cell.stored N (fun _ => full)
      ∃ D p t₁ : ℝ, 1 < D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
        ∀ t : ℝ, t₁ ≤ t → ∀ a : ℝ, ∀ z : ℤ,
          p ≤ (P.prod P).real {w | AllPairs S (g 0) D t a z (Prod.map f f w)}

/-- Supply the third input to the implication. -/
def FromGain : Prop :=
  UnitGain.{u} → Parts.ConfinedReturn.{u}

end TetrominoDeposition.Sh.Crossing.Confined
