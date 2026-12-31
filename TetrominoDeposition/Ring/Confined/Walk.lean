/-
Le Chen. The visited set and terminal lift of a one-cell ring path. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Confined.Target

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {M : ℕ} {x y q : ℤ} {V : Set ℤ} {w : List (Letter M)}

/-- Keep the terminal lift y as well as the starting lift x and all visited sites. -/
def traceRing (w : List (Letter M)) (x y q : ℤ) (V : Set ℤ) : Prop :=
  ∃ zs, Walk w.reverse x zs y q ∧ V = seen x zs

lemma record_iff : Lift.record w x q V ↔ ∃ y, traceRing w x y q V := by
  constructor
  · rintro ⟨zs,y,hp,hV⟩
    exact ⟨y,zs,hp,hV⟩
  · rintro ⟨y,zs,hp,hV⟩
    exact ⟨zs,y,hp,hV⟩

lemma traceRing.mem (h : traceRing w x y q V) : x ∈ V := by
  obtain ⟨zs,_,rfl⟩ := h
  simp [seen]

lemma trace_nil : traceRing ([] : List (Letter M)) x y q V ↔ y = x ∧ q = 0 ∧ V = {x} := by
  simp only [traceRing,List.reverse_nil,Walk]
  constructor
  · rintro ⟨_,⟨rfl,hy,hq⟩,rfl⟩
    exact ⟨hy,hq,by simp [seen]⟩
  · rintro ⟨hy,hq,rfl⟩
    exact ⟨[],⟨rfl,hy,hq⟩,by simp [seen]⟩

lemma trace_append (a : Letter M) :
    traceRing (w ++ [a]) x y q V ↔
      ∃ z r U, Edge a x z r ∧ traceRing w z y (q-r) U ∧ V = insert x U := by
  simp only [traceRing,List.reverse_append,List.reverse_singleton,List.singleton_append,Walk]
  constructor
  · rintro ⟨_,⟨z,r,zs,rfl,he,ht⟩,rfl⟩
    exact ⟨z,r,_,he,⟨zs,ht,rfl⟩,seen_cons ..⟩
  · rintro ⟨z,r,_,he,⟨zs,ht,rfl⟩,rfl⟩
    exact ⟨z::zs,⟨z,r,zs,rfl,he,ht⟩,(seen_cons ..).symm⟩

lemma trace_skip {i : ZMod M} (hi : i ≠ (x : ZMod M)) (e : Bool) :
    traceRing (w ++ [(i,Cell.cell e)]) x y q V ↔ traceRing w x y q V := by
  rw [trace_append]
  have miss (j : ℤ) (hj : j ∈ footprint (Cell.cell e)) : i + j ≠ (x : ZMod M) := by
    rw [(Cell.cell_data e).1,Finset.mem_singleton] at hj
    simpa [hj] using hi
  constructor
  · rintro ⟨z,r,U,(⟨j,hj,hj',_⟩|⟨_,rfl,rfl⟩),hr,rfl⟩
    · exact (miss _ hj hj').elim
    · rwa [insert_eq_of_mem hr.mem, ← sub_zero q]
  · exact fun hr => ⟨x,0,V,.inr ⟨miss,rfl,rfl⟩,by simpa, (insert_eq_of_mem hr.mem).symm⟩

lemma trace_hit {i : ZMod M} (hi : i = (x : ZMod M)) (e : Bool) :
    traceRing (w ++ [(i,Cell.cell e)]) x y q V ↔
      ∃ c ∈ readers (Cell.cell e), ∃ U,
        traceRing w (x+c) y (q-weight (Cell.cell e) 0 c) U ∧ V = insert x U := by
  subst i
  rw [trace_append]
  simp [Edge,(Cell.cell_data e).1]

end TetrominoDeposition.Ring.Confined
