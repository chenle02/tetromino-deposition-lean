/-
Le Chen. Path tests and insertion of a simultaneous pair. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ModelTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {M : ℕ}

def twin (i : ZMod M) := i + ((M/2 : ℕ) : ZMod M)
def duplicate (a : Letter M) : Letter M := (twin a.1,a.2)

abbrev Visit := List ℤ × ℝ × ℝ

/-- Start from a permitted lift and visit distance at least d from c.
The output lift is tested even when the word is empty. -/
def sight (v : Option Visit) (x : ℤ) (zs : List ℤ) : Prop :=
  match v with
  | none => True
  | some (I,c,d) => x ∈ I ∧ ∃ z ∈ x :: zs, d ≤ |(z:ℝ)-c|

def wins (v : Option Visit) (f g : Surface M) (s : ℝ) (w : List (Letter M)) : Prop :=
  ∃ (x : ℤ) (p : List ℤ × ℤ × ℤ), p ∈ Paths w x ∧ sight v x p.1 ∧
    s < f x + (p.2.2 : ℝ) + g p.2.1

def isCell (g : Mark) : Prop := ∃ e, g = Cell.cell e

/-- One insertion at an arbitrary cut in chronological order. The identity
for twins includes the preservation of a specified visit. -/
def PairInsertion : Prop :=
  ∀ (L : ℕ), ∀ (a : Letter (2*L)), 5 ≤ L ∨ (3 ≤ L ∧ isCell a.2) →
    ∀ (v : Option Visit) (f g : Surface (2*L)) (s : ℝ)
      (u w : List (Letter (2*L))),
      let F := wins v f g s
      (F (u ++ w) → F (u ++ [a] ++ w) ∧ F (u ++ [duplicate a] ++ w)) ∧
      (F (u ++ [a,duplicate a] ++ w) ↔
        F (u ++ [a] ++ w) ∨ F (u ++ [duplicate a] ++ w))

end TetrominoDeposition.Ring
