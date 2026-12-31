/-
Le Chen. Near-maximal paths of the two classes stay in the window of the count,
by the estimate of S1 for long paths, seen from the centre. Book, Chapter 16. A lemma of the
proof of P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsFaces
public import TetrominoDeposition.Exchange.OptionsMove
public import TetrominoDeposition.Shells.Count.Setup
public import TetrominoDeposition.Shells.Variables.Paths

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count
open Shells.Variables (LongPaths)

/-- X₀ is the system X seen from the centre (u,y) of the count at the scale r. A path of
slack at most B which is within K*W of the centre at one layer near it (in the application
the cut) stays within Λ*W through all times up to 8*r. The sites of both classes are within
M of the centre, and M also bounds the horizon. -/
def OldWindowSupply : Prop :=
  ∀ (X X₀ : AxisZ) (v N r W B T K Λ δ η M u h : ℝ) (y : ℤ) (l : Ordered.Offers),
    SeenFrom u y X₀ X → Room N r (u,(y:ℝ)) → 8 ≤ T → h ≤ B → N ≤ M →
    (∀ k, |(l.site k:ℝ)-y| ≤ M) → |(l.j:ℝ)-y| ≤ M →
    LongPaths X₀ none v r W B T K Λ δ η M →
    ∀ (j : Bool) (p : History), Contender (whole N X) (price (rewards l) j) h p →
      (∃ d, p.On none d ∧ |time d - u| ≤ T*r ∧ |(p.site d:ℝ)-y| ≤ K*W) →
      ∀ c, p.On none c → time c ∈ Icc (u-8*r) (u+8*r) → p.site c ∈ siteWindow (y:ℝ) (Λ*W)

end TetrominoDeposition.Exchange
