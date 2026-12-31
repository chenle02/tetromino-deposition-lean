/-
Le Chen. The same launch read from the two sides of a cut, for any stay reward `σ` and move
reward `ρ`. Statement only. A launch at `a` just below the cut changes the continuation at
`a`; just above the cut it changes the arrivals at `a - 1, a, a + 1`. The best total is the
same. Used for the generator comparison in the proof of P:sh-bar-price, Book, Chapter 20; the
book does not print it. One-cell version: `sSup_eHnew_transpose`
(Exchange/PriceIdentity/ShiftMaxAlg.lean).
-/
module

public import TetrominoDeposition.Bar.PriceDefs
public import TetrominoDeposition.Exchange.PriceIdentity.KBot

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Exchange.PriceIdentity (gSup)

/-- The continuation after an edge-first launch at `a`: a path at `a` stays for `σ` or goes to
a neighbour for `ρ`. Elsewhere nothing changes. -/
def contArr (σ ρ : ℝ) (a : ℤ) (H : ℤ → WithBot ℝ) (y : ℤ) : WithBot ℝ :=
  if y = a then
    max (H a + (σ : WithBot ℝ)) (max (H (a-1) + (ρ : WithBot ℝ)) (H (a+1) + (ρ : WithBot ℝ)))
  else H y

/-- The launch may be counted in the continuation or in the arrivals. -/
def LaunchTranspose : Prop :=
  ∀ (σ ρ : ℝ) (a : ℤ) (P H : ℤ → WithBot ℝ),
    BddAbove (range fun y => P y + contArr σ ρ a H y) →
    BddAbove (range fun y => launchArr σ ρ a P y + H y) →
      gSup P (contArr σ ρ a H) = gSup (launchArr σ ρ a P) H

end TetrominoDeposition.Bar
