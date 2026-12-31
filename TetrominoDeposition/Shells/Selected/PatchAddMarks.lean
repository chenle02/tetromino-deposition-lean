/-
Le Chen. The added mark changes just the prescribed stream. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchPoint
public import TetrominoDeposition.Shells.Selected.PatchWord
public import TetrominoDeposition.Cell.InsertTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular)
open Cell (Bits Tag tally insertAt fieldOf)

def addBits (n : Counts) (b : Bits) (p : Tag) (u : Time) : Bits :=
  fun q => if q.1 = p.1 then addMark (fun k => b (q.1,k)) (n q.1 u) p.2 q.2 else b q

lemma addBits_field {n : Counts} (hn : regular n) (b : Bits) (p : Tag) (u : Time) :
    insertAt p u (fieldOf n b) = fieldOf (addPoint n p.1 u) (addBits n b p u) := by
  funext z t
  obtain ⟨i,e⟩ := z
  obtain ⟨j,f⟩ := p
  change tally e (fun k => b (i,k)) (n i t) +
      (if (j,f) = (i,e) ∧ u ≤ t then 1 else 0) =
    tally e (fun k => addBits n b (j,f) u (i,k)) (addPoint n j u i t)
  by_cases h : i = j
  · subst j
    let x k := b (i,k)
    simp only [addBits,addPoint,ite_true,Prod.mk.injEq,true_and]
    rcases le_or_gt u t with ht|ht
    · simp only [ht,and_true,ite_true]
      exact (addMark_tail e x _ _ f ((hn i).2.1 ht)).symm
    simp only [ht.not_ge,and_false,ite_false,add_zero]
    exact (addMark_head e x _ _ f ((hn i).2.1 ht.le)).symm
  simp [addBits,addPoint,h,Ne.symm h]

lemma addBits_jump {n : Counts} (hn : regular n) (b : Bits) (p : Tag) {u : Time} (hu : 0 < u)
    (t : Time) (z : Tag) :
    HalfJump (Cell.storeField (insertAt p u (fieldOf n b))) t z ↔
      HalfJump (Cell.storeField (fieldOf n b)) t z ∨ (t = u ∧ z = p) := by
  obtain ⟨i,e⟩ := z
  obtain ⟨j,f⟩ := p
  by_cases he : f = e
  · subst f
    simp only [HalfJump,Cell.storeField,Int.toNat_natCast,insertAt,Prod.mk.injEq,and_true]
    exact addPoint_ring ((Cell.decomposition n hn b).2 e).1 j hu
  simp [HalfJump,Cell.storeField,insertAt,he,Ne.symm he]

end TetrominoDeposition.Shells.Selected
