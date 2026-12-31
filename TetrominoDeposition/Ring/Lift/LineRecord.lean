/-
Le Chen. The same record for a route through the actual covering launches. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Record
public import TetrominoDeposition.Graphical.Paths

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {n : Counts} {b : Cell.Bits} {x q : ℤ} {w w' : Set Time} {V : Set ℤ}

def lineRecord (n : Counts) (b : Cell.Bits) (w : Set Time) (x q : ℤ) (V : Set ℤ) : Prop :=
  ∃ cs y, Route n (Cell.marks b) 0 x w cs y q ∧ V = seen x (visits x cs)

lemma line_iff (T : Time) (I : List ℤ) (c d a : ℝ) :
    onLine T (I,c,d) a n b ↔
      ∃ x ∈ I, ∃ q V, lineRecord n b (Ioc 0 T) x q V ∧
        a < (q : ℝ) ∧ ∃ z ∈ V, d ≤ |(z:ℝ)-c| := by
  constructor
  · rintro ⟨x,⟨cs,y,q⟩,hw,⟨hx,hz⟩,hq⟩
    exact ⟨x,hx,q,_,⟨cs,y,hw,rfl⟩,hq,hz⟩
  · rintro ⟨x,hx,q,_,⟨cs,y,hw,rfl⟩,hq,hz⟩
    exact ⟨x,⟨cs,y,q⟩,hw,⟨hx,hz⟩,hq⟩

lemma line_empty (he : ∀ t ∈ w, ¬ ring n x t) :
    lineRecord n b w x q V ↔ q = 0 ∧ V = {x} := by
  have no : ∀ t ∈ w, ¬ cover n (Cell.marks b) x t :=
    fun t ht h => he t ht (Cell.cover_iff.mp h)
  constructor
  · rintro ⟨cs,y,hr,rfl⟩
    cases hr with
    | stop => exact ⟨rfl,by simp [seen,visits]⟩
    | step hu hf hit => exact (no _ hu ⟨_,_,hf,hit⟩).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨[],x,.stop no,by simp [visits,seen]⟩

lemma line_change (he : ∀ t, ring n x t → (t ∈ w ↔ t ∈ w')) :
    lineRecord n b w x q V → lineRecord n b w' x q V := by
  rintro ⟨cs,y,hr,hv⟩
  refine ⟨cs,y,?_,hv⟩
  have hmem (t) (h : cover n (Cell.marks b) x t) := he t (Cell.cover_iff.mp h)
  cases hr with
  | stop no => exact .stop fun t ht hc => no t ((hmem t hc).mpr ht) hc
  | step hu hf hh hl read tail =>
    exact .step ((hmem _ ⟨_,_,hf,hh⟩).mp hu) hf hh
      (fun t ht hc => hl t ((hmem t hc).mpr ht) hc) read tail

lemma line_window (he : ∀ t, ring n x t → (t ∈ w ↔ t ∈ w')) :
    lineRecord n b w x q V ↔ lineRecord n b w' x q V :=
  ⟨line_change he,line_change fun t ht => (he t ht).symm⟩

lemma line_hit {u : Time} {e : Bool} (hn : regular n)
    (hl : Last n (Cell.marks b) x w u x (Cell.cell e)) :
    lineRecord n b w x q V ↔
      ∃ c ∈ readers (Cell.cell e), ∃ U,
        lineRecord n b (Ioo 0 u) (x+c) (q-weight (Cell.cell e) 0 c) U ∧ V = insert x U := by
  constructor
  · rintro ⟨cs,y,hr,rfl⟩
    obtain ⟨c,hc,⟨r,z,t⟩,ht,eq⟩ := hl.split_path hn
      (show (cs,y,q) ∈ paths n (Cell.marks b) 0 x w from hr)
    simp only [Graphical.extend,sub_self,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl⟩
    exact ⟨c,hc,_,⟨r,z,by rw [add_sub_cancel_left]; exact ht,rfl⟩,
      by rw [visits,seen_cons]⟩
  · rintro ⟨c,hc,_,⟨cs,y,hr,rfl⟩,rfl⟩
    refine ⟨c::cs,y,?_,by rw [visits,seen_cons]⟩
    have hi := Route.step hl.mem hl.fire hl.hit hl.maximal hc hr
    rwa [sub_self,add_sub_cancel] at hi

end TetrominoDeposition.Ring.Lift
