/-
Le Chen. I10i V.2. Upper cost on every sufficiently long restriction of a contender.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeetingsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Shells
open Shells.Variables (Scales)

def PieceCost (S : Scales) (v s A : ℝ) (p : History) : Prop :=
  ∀ b c, p.On none b → p.On none c → b ≤ c → s ≤ time c - time b →
    cost v (p.restrict b c) ≤ A * S.B (time c - time b)

end TetrominoDeposition.Sh.Upright.Trace.Meet
