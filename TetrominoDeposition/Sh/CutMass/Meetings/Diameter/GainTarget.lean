/-
Le Chen. IV.1(1). From unit gain to arbitrary fixed radii and rewards. Book, Chapters 16
and 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Target
public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Ramp

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Refill (cost)

universe u

/-- One box, both ordered endpoints anywhere in its inner interval.
The sites of the path stay in the larger interval throughout. -/
def Gain (S : Scales) (v a t z A H D : ℝ) (X : AxisZ) : Prop :=
  ∀ i ∈ siteWindow z (A*S.W t), ∀ j ∈ siteWindow z (A*S.W t),
    ∃ p : History, Endpoints X none (before a) (before (a+t)) i j p ∧
      p.Confined none (siteWindow z (D*S.W t)) ∧ cost v p ≤ -(H*S.B t)

/-- A local increasing reader, on the product law of two stored films.
The gain and its probability cover every deterministic time and centre. -/
def ConfinedGain : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      let Q := P.map (Cell.stored N (fun _ => full))
      ∀ A H : ℝ, 0 < A → 0 < H → ∃ D p t₁ : ℝ, A < D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
        ∀ t : ℝ, t₁ ≤ t → ∀ a z : ℝ,
          let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
          ∃ E : Set AxisZ, Reads (Gain S (g 0) a t z A H D) E ∧
            R.Local (fun X => X ∈ E) ∧ R.Increasing E ∧ p ≤ (Q.prod Q).real E

/-- Amplification from, including the local reader. -/
def GainFromUnit : Prop :=
  Sh.Crossing.Confined.UnitGain.{u} → ConfinedGain.{u}

end TetrominoDeposition.Sh.Ramp
