/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q a d : ℤ} {cs l e : List ℤ}

lemma route_same_time (h : Route n b s y (Ioc s s) cs x q) : x = y ∧ q = 0 := by
  cases h with
  | stop => exact ⟨rfl,rfl⟩
  | step hu => exact (hu.1.not_ge hu.2).elim

lemma passage_instant (hn : good n) :
    passage n b s s x y = if x = y then 0 else ⊥ := by
  split
  · next h =>
    subst x
    rw [← WithBot.coe_zero, passage_coe hn le_rfl]
    refine ⟨⟨[],.stop (fun _ hv => (hv.1.not_ge hv.2).elim)⟩,?_⟩
    rintro q ⟨cs,h⟩
    exact (route_same_time h).2.le
  · next h =>
    rw [passage_bot,← not_nonempty_iff_eq_empty]
    rintro ⟨q,cs,hcs⟩
    exact h (route_same_time hcs).1

lemma self_route {v : ℕ} (h : Answer raise n b s 0 y w v) :
    ∃ cs q, Route n b s y w cs y q ∧ 0 ≤ q := by
  induction h with
  | leaf no => exact ⟨[],0,.stop no,le_rfl⟩
  | @node y w u i g l v child ih =>
    obtain ⟨hr,hw,_⟩ := step_bounds g (y-i) l.hit
    obtain ⟨cs,q,hq,hpos⟩ := ih (y-i) hr
    rw [show i + (y - i) = y by omega] at hq
    refine ⟨(y-i) :: cs,weight g (y-i) (y-i) + q,.step l.mem l.fire l.hit l.maximal hr ?_,by omega⟩
    simpa using hq

lemma passage_stay (hn : good n) (hst : s ≤ t) :
    (0 : WithBot ℤ) ≤ passage n b s t y y := by
  obtain ⟨cs,q,hq,hpos⟩ := self_route (flow_answer reads_raise hn b s 0 t y)
  rw [← WithBot.coe_zero]
  exact le_trans (WithBot.coe_le_coe.mpr hpos) (best_weight hn hst ⟨cs,hq⟩)

end TetrominoDeposition.Cell
