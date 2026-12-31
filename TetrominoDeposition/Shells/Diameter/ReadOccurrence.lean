/-
Le Chen. Tagged arrivals on the two halves of a stored record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadLayer
public import TetrominoDeposition.Graphical.Arrivals
import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ Tag)
open Graphical (Counts Time arrival)

/-- Sign of time, site and colour, integer horizon and zero-based rank. -/
abbrev Occurrence := Bool × Tag × ℕ × ℕ

def streams (s e : Bool) (X : AxisZ) : Counts :=
  fun i u => ((if s then X.1 else X.2) (i,e) u).toNat

lemma streams_meas (s e : Bool) : Measurable (streams s e) := by
  have h : Measurable (fun X : AxisZ => if s then X.1 else X.2) := by
    cases s
    · exact measurable_snd
    · exact measurable_fst
  exact Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (measurable_of_countable Int.toNat).comp ((h.eval (a := (i,e))).eval (a := t))

lemma streams_regular {X : AxisZ} (hX : RegularAxis X) (s e : Bool) :
    Graphical.regular (streams s e X) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hX
  unfold streams
  cases s
  · simpa only [Bool.false_eq_true,ite_false,Cell.storeField,Cell.fieldOf,
      Int.toNat_natCast] using ((Cell.decomposition m hm c).2 e).1
  · simpa only [ite_true,Cell.storeField,Cell.fieldOf,Int.toNat_natCast] using
      ((Cell.decomposition n hn b).2 e).1

namespace Occurrence

def tag (j : Occurrence) : Tag := j.2.1

def atTime (j : Occurrence) (X : AxisZ) : Time :=
  arrival (streams j.1 j.tag.2 X) j.tag.1 j.2.2.1 j.2.2.2

def stamp (j : Occurrence) (X : AxisZ) : ℝ :=
  if j.1 then (j.atTime X : ℝ) else -(j.atTime X : ℝ)

def active (j : Occurrence) (X : AxisZ) : Prop :=
  j.2.2.2 < streams j.1 j.tag.2 X j.tag.1 j.2.2.1

lemma stamp_meas (j : Occurrence) : Measurable j.stamp := by
  have h : Measurable j.atTime :=
    (Graphical.measurable_arrival _ _ _).comp (streams_meas j.1 j.tag.2)
  unfold stamp
  split <;> first | exact h.coe_nnreal_real | exact h.coe_nnreal_real.neg

lemma active_meas (j : Occurrence) : MeasurableSet {X | j.active X} :=
  measurableSet_lt measurable_const
    (((streams_meas j.1 j.tag.2).eval (a := j.tag.1)).eval (a := (j.2.2.1 : Time)))

end Occurrence

end TetrominoDeposition.Shells.Diameter
