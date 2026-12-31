/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.CutRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q a d : ℤ} {cs l e : List ℤ}

lemma join_window (hsr : s ≤ r) (later : Route n b r y w l z d)
    (left : w ⊆ Ioi r) (earlier : Route n b s z (Ioc s r) e x a) :
    Route n b s y (Ioc s r ∪ w) (l ++ e) x (a + d) := by
  induction later with
  | stop no =>
    rw [List.nil_append, add_zero]
    cases earlier with
    | stop hn => exact .stop fun v hv => hv.elim (hn v) (no v)
    | step hu fire hit last read tail =>
      refine .step (.inl hu) fire hit ?_ read tail
      exact fun v hv hc => hv.elim (fun h => last v h hc) fun h => (no v h hc).elim
  | @step y w u i g c rest z d hu fire hit last read tail ih =>
    have hru : r < u := left hu
    have eq : Ioc s r ∪ Ioo r u = Ioo s u := by
      ext v
      exact ⟨fun hv => hv.elim (fun h => ⟨h.1,h.2.trans_lt hru⟩)
        (fun h => ⟨hsr.trans_lt h.1,h.2⟩),
        fun h => (le_or_gt v r).imp (fun hr => ⟨h.1,hr⟩) (fun hr => ⟨hr,h.2⟩)⟩
    have sub := ih (fun _ hv => hv.1) earlier
    rw [eq] at sub
    rw [List.cons_append, add_left_comm]
    refine .step (.inr hu) fire hit ?_ read sub
    exact fun v hv hc => hv.elim (fun h => h.2.trans hru.le) fun h => last v h hc

lemma join_route (hsr : s ≤ r) (hrt : r ≤ t) (later : Route n b r y (Ioc r t) l z d)
    (earlier : Route n b s z (Ioc s r) e x a) :
    Route n b s y (Ioc s t) (l ++ e) x (a + d) := by
  rw [← Ioc_union_Ioc_eq_Ioc hsr hrt]
  exact join_window hsr later (fun _ hv => hv.1) earlier

end TetrominoDeposition.Cell
