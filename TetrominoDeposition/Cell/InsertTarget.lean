/-
Le Chen. One extra launch at one site and colour on a bounded time interval. Book, Chapters 2
and 16.
-/
module

public import TetrominoDeposition.Cell.FreshTarget
public import TetrominoDeposition.Graphical.Arrivals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

/-- Add one launch, including it in the count at its own time.
At an existing launch this adds multiplicity. -/
def insertAt (p : Tag) (u : Time) (x : ClockField) : ClockField :=
  fun q t => x q t + if p = q ∧ u ≤ t then 1 else 0

/-- The usual arrival reader, applied to a single colour. Only use
k strictly below the number of that colour at the horizon. -/
def point (x : ClockField) (p : Tag) (T : Time) (k : ℕ) : Time :=
  arrival (fun i => x (i,p.2)) p.1 T k

/-- Count each way of distinguishing one launch in (0,T].
The test sees the entire field including that launch. -/
def Insertion.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    let X := fun ω => fieldOf (N ω) (B ω)
    ∀ (p : Tag) (T : Time), Measurable (fun z : Time × ClockField => insertAt p z.1 z.2) ∧
    ∀ F : ClockField × Time → ℝ≥0∞, Measurable F →
      (∫⁻ ω, ∑ k ∈ Finset.range (X ω p T), F (X ω, point (X ω) p T k) ∂P) =
        (intensity α p.2 : ℝ≥0∞) *
        ∫⁻ u in Ioc (0:ℝ) (T:ℝ), ∫⁻ ω, F (insertAt p u.toNNReal (X ω),u.toNNReal) ∂P

end TetrominoDeposition.Cell
