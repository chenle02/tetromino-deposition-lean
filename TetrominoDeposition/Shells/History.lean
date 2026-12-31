/-
Le Chen. Finite histories with marked stays and the optional shift. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Layers
public import TetrominoDeposition.Cell.VisitWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical (readers weight)

structure Decision where
  post : Layer
  tag : Option Cell.Tag
  move : ℤ

def Decision.Allowed (d : Decision) : Prop :=
  match d.tag with
  | some z => d.move ∈ readers (Cell.cell z.2)
  | none => d.move = -1

def Decision.reward (d : Decision) : ℤ :=
  match d.tag with
  | some z => weight (Cell.cell z.2) 0 d.move
  | none => 0

structure History where
  first : Layer
  last : Layer
  start : ℤ
  steps : List Decision

namespace History

variable (p : History)

def word := p.steps.map Decision.move

/-- The step ending exactly at c has already been taken. -/
def site (c : Layer) : ℤ :=
  Cell.tracedSites p.word p.start (p.steps.takeWhile (fun d => decide (d.post ≤ c))).length

def finish := p.site p.last
def reward := (p.steps.map Decision.reward).sum
def duration := time p.last - time p.first
def displacement := p.finish - p.start

/-- Includes a stay. Time, launch site and colour identify the point. -/
def Uses (t : ℝ) (z : Cell.Tag) : Prop :=
  ∃ d ∈ p.steps, time d.post = t ∧ d.tag = some z

end History

end TetrominoDeposition.Shells
