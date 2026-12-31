/-
Le Chen. Representing the translated fields by ordinary counts and marks. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Coordinates
public import TetrominoDeposition.Shells.AxisShift.Bits
public import TetrominoDeposition.Shells.AxisShift.BackRings

@[expose] public section
noncomputable section

open Function
open scoped NNReal

namespace TetrominoDeposition.Shells.AxisShift

open Cell (Axis ClockField AxisZ moveForward storeField fieldOf)
open Graphical (regular ring Counts Time)

variable {x : Axis}

lemma channel_regular (h : RegularAxis (sealedPair x)) (e : Bool) :
    regular (channel x.1 e) ∧ regular (channel x.2 e) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := present h
  exact ⟨((Cell.decomposition n hn b).2 e).1, ((Cell.decomposition m hm c).2 e).1⟩

lemma forward_regular (a : Time) (h : RegularAxis (sealedPair x)) :
    RegularAxis (sealedPair (moveForward a x)) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := present h
  refine ⟨Cell.elapsed a n,back a n m,frontBits a n b,backBits a n b c,
    Cell.elapsed_regular hn a,back_regular hn hm a,Prod.ext ?_ ?_⟩
  · apply congrArg storeField
    funext p
    exact (congrFun (stream_front hn a b p.2) p.1).symm
  · apply congrArg storeField
    funext p
    exact (congrFun (stream_back hn hm a b c p.2) p.1).symm

end TetrominoDeposition.Shells.AxisShift
