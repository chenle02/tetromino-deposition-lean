/-
Le Chen. The local estimates on the line at the physical scale. Book, Chapter 16 (L:tt-local).
-/
module

public import TetrominoDeposition.Endgame.LocalTarget
public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Cell.TwoProfilesTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

/-- The clocks and bits of a space, with speed v(0) and scale B at integer times. -/
def lineData {Ω : Type*} (v B : ℝ → ℝ) (N : Ω → Counts) (M : Ω → Bits) : LocalData Ω :=
  ⟨N, M, v 0, fun n => B n⟩

/-- T06. One velocity v and one inverse scale B, chosen before the space, give the
data and the three inputs of `ConditionalLocal` on every marked clock space, and
L:tt-local there for the stationary law σ and for every Gaussian walk. -/
def LocalSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v B : ℝ → ℝ,
    CommonVelocityOn.{u} α v → PhysicalScaleProps v B → FixedTailBounds.{u} α v B →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let D := lineData v B N M
      D.v = velocity P D.N (marks ∘ D.A) 0 ∧
      Scales D ∧ TerminalPenalty P D ∧ FlatTails P D ∧
      (∀ σ : Gaussian.Law, StationaryRoughness.{u} α (v 0) σ → LocalBounds P D σ) ∧
      ∀ (d : ℝ≥0) (ν : Gaussian.Law) [IsProbabilityMeasure ν],
        Gaussian.Walk ν d → LocalBounds P D ν

end TetrominoDeposition.Endgame
