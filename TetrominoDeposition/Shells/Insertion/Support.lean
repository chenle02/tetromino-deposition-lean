/-
Le Chen. S6 insertion. Actual launches in the common strip after a fixed collection of
changes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Draws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type}

/-- Only a fixed subcollection is applied. Adjacent open interiors
are disjoint even if their deterministic time faces coincide. -/
def Compatible (r : I → Request) (o : I → Origin) (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ t y,
    Inside (r i).band (o i) t y → ¬ Inside (r j).band (o j) t y

def Quiet (r : I → Request) (o : I → Origin) (X : AxisZ) : Prop :=
  ∀ i z, ¬ Launch X (o i).1 z ∧ ¬ Launch X ((o i).1+(r i).band.span) z

/-- This is a statement on original samples, so no measurability
of RegularAxis on all stored records is presupposed. Every addition
in a chosen box appears once and the exterior increments are retained. -/
def Correct (read : Reader) (r : I → Request) (o : I → Origin) (J : Finset I)
    (X : AxisZ) (d : I → Code) : Prop :=
  let Y := update o J X d
  RegularAxis X ∧ RegularAxis Y ∧ Quiet r o X ∧ Quiet r o Y ∧
    (∀ i, Fresh (r i).band (read (r i).band (o i) X) (d i)) ∧
    (∀ i ∈ J, ∀ t z, Added (o i) (d i) t z →
      t ≠ 0 ∧ Inside (r i).band (o i) t z.1 ∧
      (∀ w, ¬ Launch X t w) ∧
      ∀ j ∈ J, ∀ w, Added (o j) (d j) t w → i = j ∧ z = w) ∧
    (∀ t z, Launch Y t z ↔ Launch X t z ∨ ∃ i ∈ J, Added (o i) (d i) t z) ∧
    ∀ i ∈ J, Y ∈ SuccessAt read (r i) (o i) ∧
      Merged (r i).band (read (r i).band (o i) X) (d i) (read (r i).band (o i) Y)

end TetrominoDeposition.Shells.Insertion
