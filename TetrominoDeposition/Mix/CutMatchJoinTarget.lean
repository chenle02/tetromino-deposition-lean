/-
Le Chen. A part of the proof: `Exchange/MatchJoinTarget` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchJoinTarget
public import TetrominoDeposition.Mix.CutMatchChangesTarget
public import TetrominoDeposition.Exchange.MatchChangesTarget

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (Tag Copies fillAt)
open Shells Shells.Variables Shells.Lines

/-- The changed copies Z' are Z with the launches pts, which lie inside the strips and the box. -/
structure Added (S : Spans) (r D : ℝ) (pts : Bool → Set (ℝ × Tag)) (Z Z' : Copies) : Prop where
  regular : ∀ k, RegularAxis (side k Z')
  finite : ∀ k, (pts k).Finite
  strip : ∀ k, ∀ q ∈ pts k, ∃ i, q.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)
  box : ∀ k, ∀ q ∈ pts k, |(q.2.1 : ℝ)| < (D-1) * S.W r
  adds : ∀ k t z, Launch (side k Z') t z ↔ Launch (side k Z) t z ∨ (t,z) ∈ pts k

/-- In every assignment (k,k') of the copies Y the lines of the strips are followed, and a
path that uses an addition seen in a strip keeps to one of its lines. -/
def Lined (S : Spans) (v r D e Hc : ℝ) (σ : Fin 4 → ℝ) (pts : Bool → Set (ℝ × Tag))
    (l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum) (Y : Copies) : Prop :=
  ∀ (k k' : Bool) (i : Fin 4),
    (∀ j, Follows S v (stripStart r i) r (stripSpan i) e (σ i) (l i (owner i k k') j)
      (assigned S r D Y k k')) ∧
    Single S v (stripStart r i) r (stripSpan i) e (σ i) Hc (l i (owner i k k'))
      {z ∈ seen S r D pts k k' |
        z.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)} (assigned S r D Y k k')

end TetrominoDeposition.Mix.CutMatching
