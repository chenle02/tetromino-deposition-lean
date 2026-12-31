/-
Le Chen. Cut a one-cell route at any of its traced sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedDef
public import TetrominoDeposition.Cell.RouteSize

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {n : Counts} {b : Bits} {s t : Time} {w : Set Time}
  {x y k : ℤ} {cs : List ℤ}

/-- A recursive right endpoint is open. When the requested site is
the current one, cut at the last covering launch and keep that launch
on the earlier leg. -/
lemma gap_trace_window (h : Route n (marks b) s y w cs x k)
    (hw : w ⊆ Ioi s) (hb : ∀ u ∈ w, Ioc s u ⊆ w) (j : ℕ) :
    ∃ r : Time, s ≤ r ∧ Ioc s r ⊆ w ∧ ∃ l e a d,
      Route n (marks b) r y (w ∩ Ioi r) l (tracedSites cs y j) d ∧
      Route n (marks b) s (tracedSites cs y j) (Ioc s r) e x a ∧ k = a+d := by
  induction h generalizing j with
  | @stop y w no =>
    have he : Ioc s s ⊆ w := fun _ hv => (hv.1.not_ge hv.2).elim
    exact ⟨s,le_rfl,he,[],[],0,0,.stop (fun v hv => no v hv.1),
      .stop (fun v hv => no v (he hv)),rfl⟩
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    have hsu : s < u := hw hu
    cases j with
    | zero =>
      have hno : ∀ v ∈ w ∩ Ioi u, ¬cover n (marks b) y v :=
        fun v hv hv' => (show u < v from hv.2).not_ge (last v hv.1 hv')
      exact ⟨u,hsu.le,hb u hu,[],c :: rest,_,0,.stop hno,
        .step ⟨hsu,le_rfl⟩ fire hit (fun v hv => last v (hb u hu hv)) read tail,
        (add_zero _).symm⟩
    | succ j =>
      have hy : y = i :=
        sub_eq_zero.mp (Finset.mem_singleton.mp (fits_launch (cell_fit b) fire hit read).1)
      subst i
      obtain ⟨r,hsr,hr,l,e,a,d,hl,he,hk⟩ := ih (fun _ hv => hv.1)
        (fun _ hv _ ht => ⟨ht.1,ht.2.trans_lt hv.2⟩) j
      have hru : r < u := lt_of_not_ge fun hle => (hr (show u ∈ Ioc s r from ⟨hsu,hle⟩)).2.false
      have heq : Ioo s u ∩ Ioi r = Ioo r u := by
        ext v
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsr.trans_lt h.1,h.2⟩,h.1⟩⟩
      rw [heq] at hl
      refine ⟨r,hsr,fun _ hv => hb u hu ⟨hv.1,hv.2.trans hru.le⟩,c :: l,e,a,_,
        .step ⟨hu,hru⟩ fire hit (fun v hv => last v hv.1) read hl,he,?_⟩
      omega

lemma gap_trace_cut (h : Route n (marks b) s y (Ioc s t) cs x k)
    (hst : s ≤ t) (j : ℕ) :
    ∃ r ∈ Icc s t, ∃ l e a d,
      Route n (marks b) r y (Ioc r t) l (tracedSites cs y j) d ∧
      Route n (marks b) s (tracedSites cs y j) (Ioc s r) e x a ∧ k = a+d := by
  obtain ⟨r,hsr,hr,l,e,a,d,hl,he,hk⟩ := gap_trace_window h (fun _ hv => hv.1)
    (fun _ hv _ ha => ⟨ha.1,ha.2.trans hv.2⟩) j
  have hrt : r ≤ t := hsr.eq_or_lt.elim (fun he => he.ge.trans hst)
    (fun hlt => (hr (show r ∈ Ioc s r from ⟨hlt,le_rfl⟩)).2)
  have heq : Ioc s t ∩ Ioi r = Ioc r t := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsr.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [heq] at hl
  exact ⟨r,⟨hsr,hrt⟩,l,e,a,d,hl,he,hk⟩

end TetrominoDeposition.Ages.Diagram
