/-
Le Chen. Independence on disjoint regions and deterministic future clocks. Book, Chapters 2
and 16.
-/
module

public import TetrominoDeposition.Cell.StreamsTarget
public import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

abbrev Tag := ℤ × Bool
abbrev ClockField := Tag → Time → ℕ
abbrev Observation := Tag × Time × Time

def fieldOf (n : Counts) (b : Bits) : ClockField :=
  fun p => stream p.2 n b p.1

open scoped Classical in
/-- Record counts on all intervals (s,t] contained in the given region
of each stream. Unavailable observations are set to zero. -/
def region (A : Tag → Set Time) (x : ClockField) (o : Observation) : ℕ :=
  let (p,s,t) := o
  if s ≤ t ∧ Ioc s t ⊆ A p then x p t - x p s else 0

def through (a : Tag → Time) (x : ClockField) : ClockField :=
  fun p t => x p (min t (a p))

def restart (a : Tag → Time) (x : ClockField) : ClockField :=
  fun p t => x p (a p + t) - x p (a p)

/-- Mutual independence of entire families of interval counts on
disjoint deterministic regions. The cut for restarting can vary with
site and colour. It does not depend on the sampled clocks. -/
def FreshRegions.{u} : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    let X := fun ω => fieldOf (N ω) (B ω)
    Measurable X ∧
    (∀ (ι : Type) (A : ι → Tag → Set Time),
      (∀ p, Pairwise fun i j => Disjoint (A i p) (A j p)) →
      (∀ i, Measurable (region (A i))) ∧ iIndepFun (fun i => region (A i) ∘ X) P) ∧
    ∀ a : Tag → Time, Measurable (through a) ∧ Measurable (restart a) ∧
      IndepFun (through a ∘ X) (restart a ∘ X) P ∧ IdentDistrib (restart a ∘ X) X P P

end TetrominoDeposition.Cell
