/-
Le Chen. Decisions in increasing backward time on the stored axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SwapTarget
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Graphical (ring)

/-- The time coordinate increases towards the past. -/
abbrev Layer := ℝ ×ₗ Fin 3

def time (c : Layer) : ℝ := (ofLex c).1
def before (t : ℝ) : Layer := toLex (t, 0)
def between : Layer := toLex (0, 1)
def after (t : ℝ) : Layer := toLex (t, 2)

/-- The outer none means ordinary clocks. A present option reserves
two steps, even if one or both are identities. -/
abbrev ZeroOption := Option (Option ℤ × Bool)

def IsLayer (o : ZeroOption) (c : Layer) : Prop :=
  c = before (time c) ∨ c = after (time c) ∨ (o ≠ none ∧ c = between)

/-- Orient Cell.recenter in backward time. Read only jumps of the
specified colour. Neither half rings at zero. -/
def Launch (X : Cell.AxisZ) (t : ℝ) (z : Cell.Tag) : Prop :=
  let h := if 0 < t then X.1 else X.2
  ring (fun i u => (h (i, z.2) u).toNat) z.1 (|t|).toNNReal

/-- Decisions required at site i from layer a to layer b.
Only the global shift has no launch tag. Identities are implicit. -/
def Required (X : Cell.AxisZ) (o : ZeroOption) (i : ℤ) (a b : Layer)
    (tag : Option Cell.Tag) : Prop :=
  (∃ t e, Launch X t (i, e) ∧ a = before t ∧ b = after t ∧ tag = some (i, e)) ∨
  (∃ shift, o = some (some i, shift) ∧ a = before 0 ∧ b = between ∧
    tag = some (i, true)) ∨
  (∃ site, o = some (site, true) ∧ a = between ∧ b = after 0 ∧ tag = none)

end TetrominoDeposition.Shells
