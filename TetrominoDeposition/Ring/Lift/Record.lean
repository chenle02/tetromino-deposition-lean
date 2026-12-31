/-
Le Chen. Record every integer lift seen, forgetting repetitions. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Target
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {M : ℕ} {x q : ℤ} {V : Set ℤ} {w : List (Letter M)}

/-- Positions of an output site and the successive predecessors. -/
def seen (x : ℤ) (zs : List ℤ) : Set ℤ := {z | z ∈ x :: zs}

lemma seen_cons (x y : ℤ) (zs : List ℤ) :
    seen x (y :: zs) = insert x (seen y zs) := by
  ext z
  simp [seen]

/-- x is the starting lift, q is the exact total reward and V the visited set. -/
def record (w : List (Letter M)) (x q : ℤ) (V : Set ℤ) : Prop :=
  ∃ zs y, Walk w.reverse x zs y q ∧ V = seen x zs

lemma record.mem (h : record w x q V) : x ∈ V := by
  obtain ⟨zs,y,_,rfl⟩ := h
  simp [seen]

lemma record_nil : record ([] : List (Letter M)) x q V ↔ q = 0 ∧ V = {x} := by
  simp [record,Walk,seen]

lemma record_append (a : Letter M) :
    record (w ++ [a]) x q V ↔
      ∃ z r U, Edge a x z r ∧ record w z (q-r) U ∧ V = insert x U := by
  simp only [record,List.reverse_append,List.reverse_singleton,List.singleton_append,Walk]
  constructor
  · rintro ⟨_,y,⟨z,r,zs,rfl,he,ht⟩,rfl⟩
    exact ⟨z,r,_,he,⟨zs,y,ht,rfl⟩,seen_cons ..⟩
  · rintro ⟨z,r,_,he,⟨zs,y,ht,rfl⟩,rfl⟩
    exact ⟨z::zs,y,⟨z,r,zs,rfl,he,ht⟩,(seen_cons ..).symm⟩

lemma record_skip {i : ZMod M} (hi : i ≠ (x : ZMod M)) (e : Bool) :
    record (w ++ [(i,Cell.cell e)]) x q V ↔ record w x q V := by
  rw [record_append]
  have miss (j : ℤ) (hj : j ∈ footprint (Cell.cell e)) : i + j ≠ (x : ZMod M) := by
    rw [(Cell.cell_data e).1,Finset.mem_singleton] at hj
    simpa [hj] using hi
  constructor
  · rintro ⟨z,r,U,(⟨j,hj,hj',_⟩|⟨_,rfl,rfl⟩),hr,rfl⟩
    · exact (miss _ hj hj').elim
    · rwa [insert_eq_of_mem hr.mem, ← sub_zero q]
  · exact fun hr => ⟨x,0,V,.inr ⟨miss,rfl,rfl⟩,by simpa, (insert_eq_of_mem hr.mem).symm⟩

lemma record_hit {i : ZMod M} (hi : i = (x : ZMod M)) (e : Bool) :
    record (w ++ [(i,Cell.cell e)]) x q V ↔
      ∃ c ∈ readers (Cell.cell e), ∃ U,
        record w (x+c) (q-weight (Cell.cell e) 0 c) U ∧ V = insert x U := by
  subst i
  rw [record_append]
  simp [Edge,(Cell.cell_data e).1]

lemma wins_record (I : List ℤ) (c d a : ℝ) :
    wins (some (I,c,d)) 0 0 a w ↔
      ∃ x ∈ I, ∃ q V, record w x q V ∧ a < (q : ℝ) ∧ ∃ z ∈ V, d ≤ |(z:ℝ)-c| := by
  constructor
  · rintro ⟨x,⟨zs,y,q⟩,hw,⟨hx,hz⟩,hq⟩
    exact ⟨x,hx,q,_,⟨zs,y,hw,rfl⟩,by simpa using hq,hz⟩
  · rintro ⟨x,hx,q,V,⟨zs,y,hw,rfl⟩,hq,hz⟩
    exact ⟨x,⟨zs,y,q⟩,hw,⟨hx,hz⟩,by simpa using hq⟩

end TetrominoDeposition.Ring.Lift
