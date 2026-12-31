/-
Le Chen. The bias bound E:power-bias at one fixed positive fraction.
Book, Chapter 14 (L:power-score, E:power-bias) and the proof.
-/
module

public import TetrominoDeposition.Cell.ConcentrationTarget
public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed

open Graphical Cell

/-- E:power-bias at one positive fraction: line, one cell, physical time
and slope, incoming score with the output at site zero. The mean score
never exceeds t times the velocity, and falls short by at most
C √(t log(2+t)) for t ≥ 1. The constant depends on the fraction and the
slope range only and is chosen before the clocks. -/
def PowerBias.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ U : ℝ, 0 ≤ U → ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    ∀ u : ℝ, |u| ≤ U → ∀ t : Time, 1 ≤ t →
      let m := ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 t ω ∂P
      let v := velocity P N (marks ∘ B) u
      0 ≤ (t : ℝ) * v - m ∧ (t : ℝ) * v - m ≤ C * Real.sqrt ((t : ℝ) * Real.log (2 + t))

end TetrominoDeposition.Speed
