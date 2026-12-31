/-
Le Chen. Statement only: L:mix-meet (E:mix-63, every contender meets both
extreme winners in every long interval) and L:mix-a55 (one site serves all lists of nearby
starts), with constants common to all fractions 0 < α ≤ 1. Every probability is for two
independent copies of the clocks of X, one on each side of time zero. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CostTarget
public import TetrominoDeposition.Mix.DiameterTarget
public import TetrominoDeposition.Shells.Selected.Common
public import TetrominoDeposition.Shells.Selected.Meetings

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Shells

/-- **L:mix-meet.** Here s = T^(1-κ) and As is its scale. For each list of starts in [-T^p, T^p]
with any real offers, off an event of probability C T^(-c), every contender at tolerance As meets
both extreme winners in every interval of sticky length T^(1-θ). -/
def UniformMeet.{v} : Prop :=
  ∀ p κ : ℝ, 1 ≤ p → κ ∈ Ioo (0:ℝ) (1/2) →
    ∃ θ c C T₀ : ℝ, 0 < θ ∧ 0 < c ∧ 1 ≤ C ∧ 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T As : ℝ), T₀ ≤ T →
        IsScale X (T ^ (1-κ)) As →
          ∀ m : ℕ, 0 < m → ∀ site : Fin m → ℤ, (∀ i, |(site i : ℝ)| ≤ T ^ p) →
            ∀ r : Fin m → ℝ,
              (X.law.prod X.law).real {ω | ¬ Selected.MeetsOften (T / X.α) (T ^ (1-θ) / X.α)
                (As / X.d) site r (film X ω)} ≤ C * T ^ (-c)

/-- **L:mix-a55.** Here Ar is the scale at the age T^(1-κ). Off one event of probability C T^(-c),
at once for all nonempty lists of starts within Ar² of zero and all real offers: one site at the
time 0.45 T lies on every rightmost winner, and every contender at tolerance T^ε can be led through
it without loss, changed only inside [0.40 T, 0.49 T]. -/
def UniformCommon.{v} : Prop :=
  ∀ κ ∈ Ioo (0:ℝ) (1/2), ∃ ε c C T₀ : ℝ, 0 < ε ∧ 0 < c ∧ 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T Ar : ℝ), T₀ ≤ T →
      IsScale X (T ^ (1-κ)) Ar →
        (X.law.prod X.law).real {ω | ¬ Selected.Together (T / X.α) (Ar ^ 2) (T ^ ε / X.d)
          (film X ω)} ≤ C * T ^ (-c)

/-- L:mix-meet from L:mix-a44 (C6) and the two conclusions of C10. The exposure of a winner is
proved without constants (`Shells.Selected.Exposure`), so it is not an input. -/
def MeetSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformOrdinary.{v} → UniformDiameter.{v} →
    UniformLoss.{v} → UniformMeet.{v}

/-- L:mix-a55 from L:mix-cost, L:mix-a44 (C6) and L:mix-meet. The bounds of E:mix-54 for the convex
cost follow from E:mix-43. -/
def CommonSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformCosts.{v} → UniformOrdinary.{v} →
    UniformMeet.{v} → UniformCommon.{v}

end TetrominoDeposition.Mix
