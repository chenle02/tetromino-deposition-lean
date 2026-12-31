/-
Le Chen. Concatenating and cutting confined one-cell routes. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Target
public import TetrominoDeposition.Cell.JoinRoute

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Box

open Graphical Confined Lift

variable {n : Counts} {m : Cell.Bits} {p a t : Time} {w : Set Time}
  {x y z q r : ℤ} {U V : Set ℤ}

/-- For a single cell each reader offset is the actual displacement,
so the earlier list of offsets starts at the terminal site of the later list. -/
lemma route_visits {cs : List ℤ} (h : Route n (Cell.marks m) a x w cs y q) :
    y ∈ seen x (visits x cs) ∧ ∀ es : List ℤ,
      seen x (visits x (cs ++ es)) = seen x (visits x cs) ∪ seen y (visits y es) := by
  induction h with
  | @stop x w no =>
    refine ⟨by simp [seen],?_⟩
    intro es
    have hx : x ∈ seen x (visits x es) := by simp [seen]
    rw [List.nil_append,show seen x (visits x []) = {x} by simp [seen,visits],
      singleton_union,insert_eq_of_mem hx]
  | @step x w u i g c rest y q hu hf hit last read tail ih =>
    rcases hf with ⟨_,rfl⟩
    rw [Cell.marks,(Cell.cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
    subst i
    constructor
    · rw [visits,seen_cons]
      exact mem_insert_of_mem _ ih.1
    · intro es
      simp only [List.cons_append,visits,seen_cons,ih.2,insert_union]

lemma trace_terminal (h : traceLine n m a w x y q V) : y ∈ V := by
  obtain ⟨cs,hr,rfl⟩ := h
  exact (route_visits hr).1

lemma trace_join (hpa : p ≤ a) (hw : w ⊆ Ioi a)
    (later : traceLine n m a w x z r U)
    (earlier : traceLine n m p (Ioc p a) z y q V) :
    traceLine n m p (Ioc p a ∪ w) x y (q+r) (U ∪ V) := by
  obtain ⟨cs,hl,rfl⟩ := later
  obtain ⟨es,he,rfl⟩ := earlier
  exact ⟨cs ++ es,Cell.join_window hpa hl hw he,((route_visits hl).2 es).symm⟩

lemma trace_cut (hpa : p ≤ a) (hat : a ≤ t) (h : traceLine n m p (Ioc p t) x y q V) :
    ∃ (z r l : ℤ) (U W : Set ℤ), traceLine n m a (Ioc a t) x z r U ∧
      traceLine n m p (Ioc p a) z y l W ∧ q = l+r ∧ V = U ∪ W := by
  obtain ⟨cs,hr,rfl⟩ := h
  obtain ⟨z,ls,es,l,r,hl,he,rfl,rfl⟩ := Cell.cut_route hpa hat hr
  exact ⟨z,r,l,_,_,⟨ls,hl,rfl⟩,⟨es,he,rfl⟩,rfl,(route_visits hl).2 es⟩

end TetrominoDeposition.Ring.Box
