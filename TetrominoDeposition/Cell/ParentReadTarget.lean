/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentTarget
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.CellTiltTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Time of the lower and upper cuts and the output are allowed to vary.
A closed top includes its launch. The lower cut is always open. -/
def queryTimes (closedTop : Bool) (r t : Time) : Set Time :=
  if closedTop then Ioc r t else Ioo r t

/-- Versions defined on all inputs. The countable word is read with
the discrete sigma algebra, expressed by testing each singleton. -/
def ParentReaders : Prop :=
  (∀ (s T : Time) (stay : Bool),
    ∃ read : Counts × Bits × Profile ℝ × Bits → Parents,
      Measurable read ∧ ∀ n, good n → ∀ b h R,
        read (n,b,h,R) = bestParents n b s T h stay R) ∧
  (∀ (T : Time) (closedTop : Bool),
    ∃ read : Counts × Parents × Time × Time × ℤ → List ℤ,
      (∀ l, MeasurableSet {p | read p = l}) ∧
      ∀ n, good n → ∀ b C, Legal b C → ∀ r t : Time, t ≤ T → ∀ y,
        read (n,C,r,t,y) = (selected n C (queryTimes closedTop r t) y).1)

/-- A spatial reflection interchanges left and right, also on ties. -/
def turnBits (R : Bits) : Bits := fun p => !(reflectBits R p)

def chosenWord (n : Counts) (b : Bits) (s T : Time) (h : Profile ℝ)
    (stay : Bool) (R : Bits) (w : Set Time) (y : ℤ) :=
  (selected n (bestParents n b s T h stay R) w y).1

/-- The entire list of offsets transforms with the input.
The two deterministic priority rules are exchanged by reflection. -/
def ParentSymmetries : Prop :=
  ∀ n, good n → ∀ (b : Bits) (s T : Time) (h : Profile ℝ)
    (stay : Bool) (R : Bits) (w : Set Time), BddAbove w → ∀ y : ℤ,
    let l := chosenWord n b s T h stay R w y
    (∀ d : ℤ, chosenWord (shift d n) (b ∘ bitShift d) s T (shift d h)
      stay (R ∘ bitShift d) w (y-d) = l) ∧
    chosenWord (reflectCounts n) (reflectBits b) s T (fun x => h (-x))
      stay (turnBits R) w (-y) = l.map Neg.neg

def ReadParentPaths : Prop := ParentReaders ∧ ParentSymmetries

end TetrominoDeposition.Cell
