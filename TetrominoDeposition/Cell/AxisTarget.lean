/-
Le Chen. Clocks on both sides of a deterministic space-time cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.FreshTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The first component reads forward from zero, the second backward. -/
abbrev Axis := ClockField × ClockField

def ClockPaths (x : ClockField) : Prop :=
  ∀ p, x p 0 = 0 ∧ Monotone (x p) ∧ IsCadlag (x p)

/-- At a positive cut a, read the future on (a,a+t] and the reversed
past on [a-t,a). Beyond zero continue on the old backward half. -/
def moveForward (a : Time) (x : Axis) : Axis :=
  (restart (fun _ => a) x.1, fun p t =>
    (leftLim (x.1 p) a - leftLim (x.1 p) (a-t)) + x.2 p (t-a))

/-- Use the same convention after reversing time for a negative cut.
A launch exactly at a deterministic cut has probability zero. -/
def recenter (a : ℝ) (d : ℤ) (x : Axis) : Axis :=
  let z := if 0 ≤ a then moveForward a.toNNReal x
    else (moveForward (-a).toNNReal x.swap).swap
  let q := fun p : Tag => (p.1 + d, p.2)
  (fun p => z.1 (q p), fun p => z.2 (q p))

/-- One jointly measurable reader for arbitrary cuts and sites,
agreeing on every pair of clock paths. Its law at each fixed cut is
again that of two independent halves with the original field law. -/
def AxisTranslation.{u} : Prop :=
  ∃ C : ℝ → ℤ → Axis → Axis,
    Measurable (fun w : ℝ × ℤ × Axis => C w.1 w.2.1 w.2.2) ∧
    (∀ a d (x : Axis), ClockPaths x.1 → ClockPaths x.2 → C a d x = recenter a d x) ∧
    ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      let X := fun ω => fieldOf (N ω) (B ω)
      let Q := P.map X
      (∀ᵐ ω ∂P, ClockPaths (X ω)) ∧
      ∀ a d, MeasurePreserving (C a d) (Q.prod Q) (Q.prod Q)

end TetrominoDeposition.Cell
