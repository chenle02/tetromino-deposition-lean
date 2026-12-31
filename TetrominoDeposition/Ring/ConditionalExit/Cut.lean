/-
Le Chen. Cut an ordinary one-cell path at a prescribed visited lift. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Target
public import TetrominoDeposition.Ring.DyadicBox.Concatenate

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Escape

open Graphical Lift Confined Box

variable {n : Counts} {m : Cell.Bits} {s t : Time} {x y q l : ℤ} {V : Set ℤ}

/-- In a recursive open window the cut is strictly before the parent's
launch. A visit at the current output uses its latest covering time. -/
private lemma cut_offsets {w : Set Time} {cs : List ℤ}
    (h : Route n (Cell.marks m) s x w cs y q)
    (hw : ∀ u ∈ w, s < u ∧ Ioo s u ⊆ w) (hl : l ∈ seen x (visits x cs)) :
    ∃ a, (a = s ∨ a ∈ w) ∧ ∃ (ls es : List ℤ) (r p : ℤ),
      Route n (Cell.marks m) a x (w ∩ Ioi a) ls l r ∧
      Route n (Cell.marks m) s l (Ioc s a) es y p ∧ cs = ls ++ es ∧ q = r + p := by
  induction h with
  | @stop x w no =>
    have he : l = x := by simpa [seen,visits] using hl
    subst l
    exact ⟨s,.inl rfl,[],[],0,0,.stop (fun u hu => no u hu.1),
      .stop (fun _ hu => (hu.1.not_ge hu.2).elim),rfl,rfl⟩
  | @step x w u i g c rest y q hu hf hit last read tail ih =>
    rw [visits,seen_cons,mem_insert_iff] at hl
    rcases hl with he|hl
    · subst l
      have no : ∀ v ∈ w ∩ Ioi u, ¬cover n (Cell.marks m) x v :=
        fun v hv hc => (show u < v from hv.2).not_ge (last v hv.1 hc)
      exact ⟨u,.inr hu,[],c::rest,0,_,.stop no,
        .step ⟨(hw u hu).1,le_rfl⟩ hf hit (fun _ hv _ => hv.2) read tail,
        rfl,(zero_add _).symm⟩
    · have hxi : x = i := by
        have hhit := hit
        rw [← hf.2,Cell.marks,(Cell.cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hhit
        exact hhit
      rw [hxi] at hl
      obtain ⟨a,ha,ls,es,r,p,hlate,hearly,rfl,rfl⟩ :=
        ih (fun _ hv => ⟨hv.1,fun _ hz => ⟨hz.1,hz.2.trans hv.2⟩⟩) hl
      have hsa : s ≤ a := ha.elim (fun e => e.ge) (fun h => h.1.le)
      have hau : a < u := ha.elim (fun e => e.trans_lt (hw u hu).1) (fun h => h.2)
      have heq : Ioo s u ∩ Ioi a = Ioo a u := by
        ext v
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsa.trans_lt h.1,h.2⟩,h.1⟩⟩
      rw [heq] at hlate
      exact ⟨a,ha.imp_right (fun h => (hw u hu).2 h),c::ls,es,_,p,
        .step ⟨hu,hau⟩ hf hit (fun v hv => last v hv.1) read hlate,
        hearly,rfl,(add_assoc _ _ _).symm⟩

/-- Prescribe the site at the cut. The earlier physical interval contains
the cut launch, and both pieces record the site shared by the two ends. -/
lemma cut_visit (hst : s ≤ t) (h : traceLine n m s (Ioc s t) x y q V) (hl : l ∈ V) :
    ∃ a ∈ Icc s t, ∃ (r p : ℤ) (U W : Set ℤ),
      traceLine n m a (Ioc a t) x l r U ∧ traceLine n m s (Ioc s a) l y p W ∧
      q = r + p ∧ V = U ∪ W := by
  obtain ⟨cs,hr,rfl⟩ := h
  obtain ⟨a,ha,ls,es,r,p,hlate,hearly,rfl,rfl⟩ :=
    cut_offsets hr (fun _ hv => ⟨hv.1,fun _ hz => ⟨hz.1,hz.2.le.trans hv.2⟩⟩) hl
  have hat : a ∈ Icc s t := by
    rcases ha with rfl|ha
    · exact ⟨le_rfl,hst⟩
    · exact ⟨ha.1.le,ha.2⟩
  have heq : Ioc s t ∩ Ioi a = Ioc a t := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hat.1.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [heq] at hlate
  exact ⟨a,hat,r,p,_,_,⟨ls,hlate,rfl⟩,⟨es,hearly,rfl⟩,rfl,(route_visits hlate).2 es⟩

end TetrominoDeposition.Ring.Escape
