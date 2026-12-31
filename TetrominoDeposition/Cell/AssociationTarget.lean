/-
Le Chen. Association under insertion of sticky or supported launches. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.InsertTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The condition on the event after pulling back any copying operation
to the underlying field. It concerns each positive-rate tag, for almost
all positive times and almost all original samples. -/
def MonotoneByInsertion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : unitInterval) (X : Ω → ClockField) (up : Bool) (D : Set ClockField) : Prop :=
  ∀ p : Tag, 0 < intensity α p.2 →
    ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), ∀ᵐ ω ∂P,
      if up then (X ω ∈ D → insertAt p u.toNNReal (X ω) ∈ D)
      else (insertAt p u.toNNReal (X ω) ∈ D → X ω ∈ D)

/-- Each coordinate is one half-open time interval on one tag. -/
structure Bins (ι : Type) where
  tag : ι → Tag
  lo : ι → Time
  hi : ι → Time
  le : ∀ i, lo i ≤ hi i
  apart : ∀ i j, i ≠ j → tag i = tag j → Disjoint (Ioc (lo i) (hi i)) (Ioc (lo j) (hi j))

def Bins.counts {ι : Type} (g : Bins ι) (x : ClockField) (i : ι) :=
  x (g.tag i) (g.hi i) - x (g.tag i) (g.lo i)

/-- Conditional monotonicity for an increasing event, with denominators
cleared. At zero-mass vectors the inequality is automatic. -/
def AtomOrder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : unitInterval) (X : Ω → ClockField) : Prop :=
  ∀ D, MeasurableSet D → MonotoneByInsertion P α X true D →
  ∀ (ι : Type) [Fintype ι] (g : Bins ι) (n m : ι → ℕ), n ≤ m →
    P.real {ω | X ω ∈ D ∧ g.counts (X ω) = n} * P.real {ω | g.counts (X ω) = m} ≤
    P.real {ω | X ω ∈ D ∧ g.counts (X ω) = m} * P.real {ω | g.counts (X ω) = n}

/-- L:tt-association on the marked field. All events must have the same
direction of monotonicity. A finite indexing type allows repeated events. -/
def Association.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    let X := fun ω => fieldOf (N ω) (B ω)
    AtomOrder P α X ∧
    ∀ (ι : Type) [Fintype ι] (up : Bool) (D : ι → Set ClockField),
      (∀ i, MeasurableSet (D i)) → (∀ i, MonotoneByInsertion P α X up (D i)) →
      (∏ i, P.real {ω | X ω ∈ D i}) ≤ P.real {ω | ∀ i, X ω ∈ D i}

end TetrominoDeposition.Cell
