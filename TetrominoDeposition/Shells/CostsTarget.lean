/-
Le Chen. The cost between two given sites on any slab. Book, Chapter 16 (L:tt-bins,
P:tt-cost).
-/
module

public import TetrominoDeposition.Shells.TiltedTarget
public import TetrominoDeposition.Shells.Dual.StandingTarget
public import TetrominoDeposition.Shells.Dual.Target
public import TetrominoDeposition.Shells.Diameter.BinsTarget
public import TetrominoDeposition.Shells.Interior.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Costs

open Cell (AxisZ)
open Graphical (Counts)
open Variables (Scales Shape)

universe u

/-- P:tt-cost on the slab [a,a+T], for every real a, every real centre y and
every T ≥ 1. The event is measurable, reads the clocks of the closed slab only
and gives both inequalities on each regular axis with no launch at the two
faces. B₀ comes before ε, and all constants before the slab. -/
def SlabCosts {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, ε ∈ Ioo (0:ℝ) (1/4) →
    ∃ (F : Shape) (C : ℝ) (k : ℕ), F.Valid S v B₀ ∧ 1 ≤ C ∧ 1 ≤ k ∧
      ∀ T : ℝ, 1 ≤ T → ∀ a y u : ℝ, 1 ≤ u →
        ∃ A : Set AxisZ, MeasurableSet A ∧
          (Diameter.Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
          P.real {ω | f ω ∉ A} ≤ C * Real.exp (-u) ∧
          ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ A →
            Interior.CostComparison S (v 0) F ε C k a T y u X

/-- H08 from the changes of origin, the joins, the tilted maxima, the penalty for one bin and the
dual cost. The exponential moments of are not an input. -/
def CostSupply : Prop :=
  LineInput.{u} → AxisShift.{u} → Ring.Joins.{u} → Cell.ScoreDeficit.{u} →
  HistoryJoinSupply.{u} → Tilted.TiltedSupply.{u} → Diameter.PhysicalBins.{u} →
  Dual.DualStanding.{u} → Dual.DeterministicDual →
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v : ℝ → ℝ, Cell.CommonVelocityOn.{u} α v →
    ∀ S : Scales, S.Physical v → Cell.FixedTailBounds.{u} α v S.B →
      Ring.Join.Directions.{u} α (v 0) S.B →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        SlabCosts (P.prod P) (Prod.map (Cell.stored N M) (Cell.stored N M)) S v

end TetrominoDeposition.Shells.Costs
