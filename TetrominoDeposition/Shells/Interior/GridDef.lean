/-
Le Chen. The finite mesh on the signed clock axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Transfers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Cell (RecordZ stored)
open Graphical (Counts Time)

abbrev GridCoord (n : ℕ) (J : Finset ℤ) := Fin n × ↥J × Bool

def gridEdge (a b : ℝ) (n i : ℕ) := a + i * (b-a)/n

def gridTag {n : ℕ} {J : Finset ℤ} (c : GridCoord n J) : Tag :=
  (c.2.1.val,c.2.2)

def gridCount (x : RecordZ) (z : Tag) (l r : ℝ) : ℕ :=
  (x z r.toNNReal).toNat - (x z l.toNNReal).toNat

/-- On the reflected half the interval convention is reversed.
Release both deterministic faces once their quietness is known. -/
def grid (a b : ℝ) (n : ℕ) (J : Finset ℤ) (X : AxisZ) (c : GridCoord n J) : Bool :=
  let l := gridEdge a b n c.1
  let r := gridEdge a b n (c.1.val+1)
  decide (0 < gridCount X.1 (gridTag c) l r + gridCount X.2 (gridTag c) (-r) (-l))

def GridExact (a b : ℝ) (n : ℕ) (J : Finset ℤ) (X : AxisZ) : Prop :=
  ∀ c : GridCoord n J, grid a b n J X c = true ↔
    ∃ t ∈ Ioo (gridEdge a b n c.1) (gridEdge a b n (c.1.val+1)),
      Launch X t (c.2.1.val,c.2.2)

def GridQuiet (a b : ℝ) (n : ℕ) (X : AxisZ) : Prop :=
  ∀ i : ℕ, ∀ z : Tag, ¬ Launch X (gridEdge a b n i) z

end TetrominoDeposition.Shells.Interior
