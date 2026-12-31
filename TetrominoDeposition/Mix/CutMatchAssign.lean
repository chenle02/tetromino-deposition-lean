/-
Le Chen. A part of the proof: `Exchange/MatchAssign` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchAssign
public import TetrominoDeposition.Mix.CutMatchBase
public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Shells.Diameter.ReadOccurrence

@[expose] public section
noncomputable section

open Set Filter Topology Function

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Tag Horizon refill splice Copies exchangeAt fillAt)
open Shells Graphical

/-- Assignment (k,l): the clocks of the copy l in the hole and of the copy k off it. -/
theorem assigned_launch {S : Spans} {r D : ℝ} {Z : Copies}
    (hZ : ∀ k, Counted (Variables.side k Z)) (k l : Bool) (t : ℝ) (z : Tag) :
    Launch (assigned S r D Z k l) t z ↔ if |t| ≤ hole S r D 1 z
      then Launch (Variables.side l Z) t z else Launch (Variables.side k Z) t z := by
  by_cases h : k = l
  · subst h
    simp [assigned]
  · have e : assigned S r D Z k l =
        refill (hole S r D 1) (Variables.side k Z) (Variables.side l Z) := by
      rw [assigned,ite_eq_right h]
      cases k <;> cases l <;> first | exact absurd rfl h | rfl
    rw [e]
    exact refill_launch (hZ k) (hZ l) _ t z

/-- The additions seen by the assignment (k,l): those of l in the hole, those of k off it. -/
def seen (S : Spans) (r D : ℝ) (pts : Bool → Set (ℝ × Tag)) (k l : Bool) :
    Set (ℝ × Tag) :=
  {q | if |q.1| ≤ hole S r D 1 q.2 then q ∈ pts l else q ∈ pts k}

/-- Adding launches commutes with the filling and the assignment, for additions off the
small hole. The filling itself, and the changed copies after it, need not be regular. -/
theorem assigned_adds {S : Spans} {r D h : ℝ} {Z Z' f : Copies}
    {pts : Bool → Set (ℝ × Tag)} (hZ : ∀ k, RegularAxis (Variables.side k Z))
    (hZ' : ∀ k, RegularAxis (Variables.side k Z'))
    (hf : ∀ k, RegularAxis (Variables.side k (fillAt (hole S r D h) Z f)))
    (ha : ∀ k t z, Launch (Variables.side k Z') t z ↔
      Launch (Variables.side k Z) t z ∨ (t,z) ∈ pts k)
    (ho : ∀ k, ∀ q ∈ pts k, (hole S r D h q.2:ℝ) < |q.1|) (k l : Bool) (t : ℝ) (z : Tag) :
    Launch (assigned S r D (fillAt (hole S r D h) Z' f) k l) t z ↔
      Launch (assigned S r D (fillAt (hole S r D h) Z f) k l) t z ∨
        (t,z) ∈ seen S r D pts k l := by
  have e {W : Copies} (k : Bool) : Variables.side k (fillAt (hole S r D h) W f) =
      refill (hole S r D h) (Variables.side k W)
        (Variables.side k (fillAt (hole S r D h) Z f)) := by
    rw [side_fill,side_fill,refill_refill]
  have cf := fun k => counted (hf k)
  have cf' : ∀ k, Counted (Variables.side k (fillAt (hole S r D h) Z' f)) := fun k => by
    rw [e]
    exact (counted (hZ' k)).refill (cf k) _
  have key (k : Bool) : Launch (Variables.side k (fillAt (hole S r D h) Z' f)) t z ↔
      Launch (Variables.side k (fillAt (hole S r D h) Z f)) t z ∨ (t,z) ∈ pts k := by
    rw [e (W := Z'),refill_launch (counted (hZ' k)) (cf k)]
    conv_rhs => rw [e (W := Z),refill_launch (counted (hZ k)) (cf k)]
    split_ifs with hb
    · exact (or_iff_left fun hq => (ho k _ hq).not_ge hb).symm
    · exact ha k t z
  rw [assigned_launch cf',assigned_launch cf]
  simp only [seen,mem_ofPred_eq]
  split_ifs
  exacts [key l,key k]

end TetrominoDeposition.Mix.CutMatching
