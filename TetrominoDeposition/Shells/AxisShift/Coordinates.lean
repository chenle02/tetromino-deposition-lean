/-
Le Chen. Reading the two halves in real time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Storage

@[expose] public section
noncomputable section

open Function
open scoped NNReal

namespace TetrominoDeposition.Shells.AxisShift

open Cell (Axis ClockField AxisZ moveForward storeField fieldOf)
open Graphical (regular ring Counts Time)

def sealedPair (x : Axis) : AxisZ := (storeField x.1,storeField x.2)

def channel (x : ClockField) (e : Bool) : Counts := fun i => x (i,e)

lemma present {x : Axis} (h : RegularAxis (sealedPair x)) :
    ∃ (n m : Counts) (b c : Cell.Bits), regular n ∧ regular m ∧
      x = (fieldOf n b,fieldOf m c) := by
  obtain ⟨n,m,b,c,hn,hm,he⟩ := h
  refine ⟨n,m,b,c,hn,hm,?_⟩
  have ha := congrArg (Prod.map decode decode) he
  simpa only [sealedPair,Prod.map_apply,decode_store] using ha

lemma first_launch (x : Axis) {t : ℝ} (ht : 0 < t) (i : ℤ) (e : Bool) :
    Launch (sealedPair x) t (i,e) ↔ ring (channel x.1 e) i t.toNNReal := by
  simp only [Launch,sealedPair,ite_eq_left ht,storeField,Int.toNat_natCast,abs_of_pos ht]
  rfl

lemma second_launch (x : Axis) {t : ℝ} (ht : t < 0) (i : ℤ) (e : Bool) :
    Launch (sealedPair x) t (i,e) ↔ ring (channel x.2 e) i (-t).toNNReal := by
  simp only [Launch,sealedPair,ite_eq_right ht.not_gt,storeField,Int.toNat_natCast,
    abs_of_neg ht]
  rfl

lemma no_zero (x : AxisZ) (z : Cell.Tag) : ¬ Launch x 0 z := by
  simp [Launch,ring]

end TetrominoDeposition.Shells.AxisShift
