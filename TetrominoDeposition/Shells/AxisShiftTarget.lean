/-
Le Chen. Deterministic changes of origin on the stored clock axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Ordinary
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Shells

open Cell (AxisZ)
open Graphical (Counts)

/-- Increasing backward time. New coordinates (t,i) read old (t+a,i+d).
At the new origin the two halves omit any launch at the cut. For each
fixed cut this loses no launch almost surely. The simultaneous assertion
is on the original pair of samples, as in LineInput. -/
def AxisShift.{u} : Prop :=
  ∃ C : ℝ → ℤ → AxisZ → AxisZ,
    Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) ∧
    (∀ a d X, RegularAxis X →
      RegularAxis (C a d X) ∧
      ∀ t i e, Launch (C a d X) t (i,e) ↔ t ≠ 0 ∧ Launch X (t+a) (i+d,e)) ∧
    ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let Q := P.map h
      let μ := Q.prod Q
      ∀ a d, MeasurePreserving (C a d) μ μ ∧
        ∀ᵐ w ∂P.prod P, ∀ t i e,
          Launch (C a d (f w)) t (i,e) ↔ Launch (f w) (t+a) (i+d,e)

end TetrominoDeposition.Shells
