/-
Le Chen. T:sh-order, I10f. Return, gain and loss in P:sh-bar-count IV.1. Book, Chapter
20. L:tt-return and P:tt-force in Chapter 16. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightLocalTarget
public import TetrominoDeposition.Sh.UprightRepeatTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical Shells Shells.Variables

universe u

/-- A strict flat shortfall, then half its size simultaneously on
one narrow bin, with the same lower bounds at all deterministic cuts. -/
def NarrowShortfall (S : Scales) (v : ℝ) : Prop :=
  ∃ c p δ t₁ : ℝ, 0 < c ∧ 0 < p ∧ 0 < δ ∧ S.t₀ ≤ t₁ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      (∀ t : Time, t₁ ≤ (t:ℝ) →
        p ≤ P.real {ω | c*S.B t < (t:ℝ)*v - field N t 0 0 ω}) ∧
      ∀ t : ℝ, t₁ ≤ t → ∀ (e : Time) (a b : Layer), panel e 1 t a b → ∀ z : ℝ,
        let E := {ω | boxLoss v (c*S.B t/2) a b (siteWindow z (δ*S.W t)) univ (N ω)}
        NullMeasurableSet E P ∧ p/2 ≤ P.real E

/-- L:tt-return in book units. The two endpoints are at the same given site. -/
def GainOnReturn (S : Scales) (v : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ (e : Time) (a b : Layer), panel e 1 t a b → ∀ i : ℤ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        let E := {ω | connect v (N ω) a b i i (-(H*S.B t))}
        NullMeasurableSet E P ∧ p ≤ P.real E

/-- P:tt-force. Each of the two events has probability at least p.
The loss tests all paths from the inner interval with unrestricted range. -/
def ForceBounds (S : Scales) (v : ℝ) : Prop :=
  ∀ A H : ℝ, 0 < A → 0 < H → ∃ D p t₁ : ℝ, A < D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ (e : Time) (a b : Layer), panel e 1 t a b → ∀ z : ℝ,
      let I := siteWindow z (A*S.W t)
      let J := siteWindow z (D*S.W t)
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        let G := {ω | boxGain v (H*S.B t) a b I J (N ω)}
        let L := {ω | boxLoss v (H*S.B t) a b I univ (N ω)}
        (NullMeasurableSet G P ∧ p ≤ P.real G) ∧ (NullMeasurableSet L P ∧ p ≤ P.real L)

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

open Shells.Variables

/-- The probability part of IV.1 on a single speed and physical scale.
The earlier IV.1 inputs are repetition, association and the box laws. -/
def UprightForce.{u} : Prop :=
  UprightPaths.{u} → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Speed.{u} g → Upright.FlatMoments.{u} → Upright.FixedTails.{u} (g 0) S.B →
    Upright.Preliminary.{u} S.B → Upright.OneScale.{u} (g 0) S →
    Upright.SupportBounds S g → Upright.SlabCosts.{u} S g → Upright.Intervals.{u} S (g 0) →
    Upright.RepeatedBarriers.{u} S (g 0) → Upright.AssociatedClocks.{u} →
    Upright.BoxLaws.{u} →
    Upright.NarrowShortfall.{u} S (g 0) ∧ Upright.GainOnReturn.{u} S (g 0) ∧
      Upright.ForceBounds.{u} S (g 0)

end TetrominoDeposition.Sh
