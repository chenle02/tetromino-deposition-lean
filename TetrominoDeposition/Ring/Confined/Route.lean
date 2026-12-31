/-
Le Chen. Confined routes with both endpoint lifts and an arbitrary initial time. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.Confined.Target

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {n : Counts} {b : Cell.Bits} {s : Time} {x y q : ℤ} {w w' : Set Time} {V : Set ℤ}

def traceLine (n : Counts) (b : Cell.Bits) (s : Time) (w : Set Time)
    (x y q : ℤ) (V : Set ℤ) : Prop :=
  ∃ cs, Route n (Cell.marks b) s x w cs y q ∧ V = seen x (visits x cs)

lemma traceLine.mem (h : traceLine n b s w x y q V) : x ∈ V := by
  obtain ⟨cs,_,rfl⟩ := h
  simp [seen]

lemma lineRecord_iff : lineRecord n b w x q V ↔ ∃ y, traceLine n b 0 w x y q V := by
  constructor
  · rintro ⟨cs,y,hr,hv⟩
    exact ⟨y,cs,hr,hv⟩
  · rintro ⟨y,cs,hr,hv⟩
    exact ⟨cs,y,hr,hv⟩

lemma route_empty (he : ∀ t ∈ w, ¬ ring n x t) :
    traceLine n b s w x y q V ↔ y = x ∧ q = 0 ∧ V = {x} := by
  have no : ∀ t ∈ w, ¬ cover n (Cell.marks b) x t :=
    fun t ht h => he t ht (Cell.cover_iff.mp h)
  constructor
  · rintro ⟨cs,hr,rfl⟩
    cases hr with
    | stop => exact ⟨rfl,rfl,by simp [seen,visits]⟩
    | step hu hf hit => exact (no _ hu ⟨_,_,hf,hit⟩).elim
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨[],.stop no,by simp [visits,seen]⟩

private lemma route_change (he : ∀ t, ring n x t → (t ∈ w ↔ t ∈ w')) :
    traceLine n b s w x y q V → traceLine n b s w' x y q V := by
  rintro ⟨cs,hr,hv⟩
  refine ⟨cs,?_,hv⟩
  have hmem (t) (h : cover n (Cell.marks b) x t) := he t (Cell.cover_iff.mp h)
  cases hr with
  | stop no => exact .stop fun t ht hc => no t ((hmem t hc).mpr ht) hc
  | step hu hf hh hl read tail =>
    exact .step ((hmem _ ⟨_,_,hf,hh⟩).mp hu) hf hh
      (fun t ht hc => hl t ((hmem t hc).mpr ht) hc) read tail

lemma route_window (he : ∀ t, ring n x t → (t ∈ w ↔ t ∈ w')) :
    traceLine n b s w x y q V ↔ traceLine n b s w' x y q V :=
  ⟨route_change he,route_change fun t ht => (he t ht).symm⟩

lemma route_hit {u : Time} {e : Bool} (hn : regular n)
    (hl : Last n (Cell.marks b) x w u x (Cell.cell e)) :
    traceLine n b s w x y q V ↔
      ∃ c ∈ readers (Cell.cell e), ∃ U,
        traceLine n b s (Ioo s u) (x+c) y (q-weight (Cell.cell e) 0 c) U ∧ V = insert x U := by
  constructor
  · rintro ⟨cs,hr,rfl⟩
    obtain ⟨c,hc,⟨r,z,t⟩,ht,eq⟩ := hl.split_path hn
      (show (cs,y,q) ∈ paths n (Cell.marks b) s x w from hr)
    simp only [Graphical.extend,sub_self,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl⟩
    exact ⟨c,hc,_,⟨r,by rw [add_sub_cancel_left]; exact ht,rfl⟩,
      by rw [visits,seen_cons]⟩
  · rintro ⟨c,hc,_,⟨cs,hr,rfl⟩,rfl⟩
    refine ⟨c::cs,?_,by rw [visits,seen_cons]⟩
    have hi := Route.step hl.mem hl.fire hl.hit hl.maximal hc hr
    rwa [sub_self,add_sub_cancel] at hi

end TetrominoDeposition.Ring.Confined
