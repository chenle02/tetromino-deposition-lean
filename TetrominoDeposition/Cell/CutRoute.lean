/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.PassageTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q a d : ℤ} {cs l e : List ℤ}

/-- Keep the left boundary fixed during recursion. A recursive right end
is open, while the physical end of the full window is closed. -/
lemma cut_window (hsr : s ≤ r) (h : Route n b s y w cs x q)
    (base : Ioc s r ⊆ w) (left : w ⊆ Ioi s) :
    ∃ z l e a d, Route n b r y (w ∩ Ioi r) l z d ∧
      Route n b s z (Ioc s r) e x a ∧ cs = l ++ e ∧ q = a + d := by
  induction h with
  | stop no =>
    exact ⟨_, [], [], 0, 0, .stop (fun v hv => no v hv.1),
      .stop (fun v hv => no v (base hv)), rfl, rfl⟩
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    by_cases hr : r < u
    · obtain ⟨z, l, e, a, d, hl, he, rfl, rfl⟩ :=
        ih (fun _ hv => ⟨hv.1,hv.2.trans_lt hr⟩) (fun _ hv => hv.1)
      have eq : Ioo s u ∩ Ioi r = Ioo r u := by
        ext v
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsr.trans_lt h.1,h.2⟩,h.1⟩⟩
      rw [eq] at hl
      exact ⟨z, c :: l, e, a, _, .step ⟨hu,hr⟩ fire hit (fun v hv => last v hv.1)
        read hl, he, rfl, by omega⟩
    · have no : ∀ v ∈ w ∩ Ioi r, ¬cover n b y v :=
        fun v hv hc => hr (lt_of_lt_of_le hv.2 (last v hv.1 hc))
      exact ⟨y, [], _, _, 0, .stop no, .step ⟨left hu,le_of_not_gt hr⟩ fire hit
        (fun v hv => last v (base hv)) read tail, rfl, (add_zero _).symm⟩

lemma cut_route (hsr : s ≤ r) (hrt : r ≤ t) (h : Route n b s y (Ioc s t) cs x q) :
    ∃ z l e a d, Route n b r y (Ioc r t) l z d ∧
      Route n b s z (Ioc s r) e x a ∧ cs = l ++ e ∧ q = a + d := by
  have eq : Ioc s t ∩ Ioi r = Ioc r t := by
    ext v
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsr.trans_lt h.1,h.2⟩,h.1⟩⟩
  simpa only [eq] using cut_window hsr h (fun _ hv => ⟨hv.1,hv.2.trans hrt⟩)
    (fun _ hv => hv.1)

end TetrominoDeposition.Cell
