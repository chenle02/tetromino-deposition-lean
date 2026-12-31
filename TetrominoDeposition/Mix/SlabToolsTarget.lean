/-
Le Chen. Three tools for the proof of `SlabTestsSupply`. Helper
statements, not numbered results of the book.
-/
module

public import TetrominoDeposition.Mix.BoxRedrawPair
public import TetrominoDeposition.Mix.SetGainTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw

/-- Every site within m of i is reached from i, traced backwards from the age t to the age s, when
the duration is at least 2m. The test reads the sites within m of i only. The lengths of the
interval of reached sites are Poisson (`Cell.cellReach`). -/
def ReachTest.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (i : ℤ) (s t : Time) (m : ℕ), s ≤ t →
    2 * (m:ℝ) ≤ (t:ℝ) - s →
    ∃ G : Set ClockField, IsLocal (strip (closeSites i m) (X.physical s) (X.physical t)) G ∧
      X.law {ω | clocksOf X.N X.B ω ∈ G} ≤ ENNReal.ofReal (2 * Real.exp (-((t:ℝ) - s) / 8)) ∧
      ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∉ G → ∀ z : ℤ, |(z:ℝ) - i| ≤ m →
        ∃ (c : List ℤ) (q : ℝ), NoiseRoute X.d (eClocks X ω) (sNoise X ω) s true t i c z q

/-- A local test of the marked clocks is a test of the box input. This is the converse of
`box_local`. -/
def FieldBox.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ) (s t : Time), s ≤ t →
    ∀ G : Set ClockField, IsLocal (strip Z (X.physical s) (X.physical t)) G →
    ∃ F : Set (Z → Time → ℕ × ℝ), MeasurableSet F ∧
      ∀ᵐ ω ∂X.law, boxInput (eClocks X) (sNoise X) Z s t ω ∈ F ↔ clocksOf X.N X.B ω ∈ G

/-- Tests on disjoint time intervals fail together with at most the product of the chances. -/
def BlockTests.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ) (τ : ℕ → Time), Antitone τ →
    ∀ (G : ℕ → Set ClockField) (p : ℝ≥0∞) (M : ℕ),
      (∀ j < M, IsLocal (strip Z (X.physical (τ (j+1))) (X.physical (τ j))) (G j)) →
      (∀ j < M, X.law {ω | clocksOf X.N X.B ω ∈ G j} ≤ p) →
      IsLocal (strip Z (X.physical (τ M)) (X.physical (τ 0))) {x | ∀ j < M, x ∈ G j} ∧
        X.law {ω | ∀ j < M, clocksOf X.N X.B ω ∈ G j} ≤ p ^ M

/-- The first tools. -/
def SlabTools.{v} : Prop := ReachTest.{v} ∧ FieldBox.{v} ∧ BlockTests.{v}

end TetrominoDeposition.Mix
