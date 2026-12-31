/-
Le Chen. Separate starting and terminal rewards with omissions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Centre

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

/-- Two problems with a separate pair of face rewards for each. -/
abbrev Face := ℤ → WithBot ℝ
abbrev Rewards := Bool → Face × Face

def price (b : Rewards) (j : Bool) := Faces (b j).1 (b j).2

def whole (N : ℝ) (X : AxisZ) (p : History) :=
  p.Across X none (before 0) (after N)

def Reached (N : ℝ) (X : AxisZ) (b : Rewards) :=
  ∀ j, Attained (whole N X) (price b j)

variable {Y : Type*} [MeasurableSpace Y]

/-- The omission indicator and the value on the finite part are measurable
at each site. The placeholder zero at omitted sites is never offered. -/
def MeasurableFace (a : AxisZ × Y → Face) :=
  ∀ i, MeasurableSet {w | a w i = ⊥} ∧
    Measurable (fun w => WithBot.unbotD 0 (a w i))

def MeasurableRewards (b : AxisZ × Y → Rewards) :=
  ∀ j, MeasurableFace (fun w => (b w j).1) ∧ MeasurableFace (fun w => (b w j).2)

end TetrominoDeposition.Shells.Count
