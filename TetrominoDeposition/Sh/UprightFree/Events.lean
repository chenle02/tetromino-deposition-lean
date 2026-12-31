/-
Le Chen. I11b, P:sh-bar-count A2. Deterministic cuts for the backward search, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFreeTimesTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.Free.Objects

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

/-- Search in backward time. The deterministic cuts include the slab endpoints. -/
abbrev Grid (e : Time) (s : ℝ) := ↥(Free.cuts (-((e:ℝ) + s)) s)

instance (e : Time) (s : ℝ) : Countable (Grid e s) :=
  (Free.cuts_countable _ _).to_subtype

/-- Compare on the two outer faces, retaining the payments at both cuts. -/
def Hit (S : Scales) (v s : ℝ) (z i j : ℤ) (l r b : ℝ) (n : Counts) : Prop :=
  ∃ p, path n (before l) (after r) p ∧ p.start ∈ Free.bin S s z i ∧
    p.finish ∈ Free.bin S s z j ∧ b < centred v p

def SomeHit (S : Scales) (v : ℝ) (e : Time) (s : ℝ) (z i j : ℤ) (b : ℝ) (n : Counts) : Prop :=
  ∃ l r : Grid e s, l.val < r.val ∧ Hit S v s z i j l.val r.val b n

end TetrominoDeposition.Sh.Upright.A2
