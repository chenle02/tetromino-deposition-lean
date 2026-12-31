/-
Le Chen. A route staying at the terminal site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalTarget
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Cell.FlatClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

lemma hit_site {g : Mark} (hf : fires n (marks b) i t g)
    (hj : y - i ∈ footprint g) : i = y := by
  rw [← hf.2] at hj
  simpa [marks, (cell_data _).1, sub_eq_zero, eq_comm] using hj

lemma unit_step {g : Mark} (hf : fires n (marks b) i t g)
    {a : ℤ} (ha : a ∈ readers g) : -1 ≤ a ∧ a ≤ 1 := by
  rw [← hf.2, marks, (cell_data _).2.1] at ha
  split at ha <;> simp only [Finset.mem_insert, Finset.mem_singleton] at ha <;> omega

lemma path_start (h : Route n (marks b) s y w cs x q) : x = y + cs.sum := by
  induction h with
  | stop => simp
  | step _ hf hj _ _ _ ih => rw [ih, hit_site hf hj, List.sum_cons, add_assoc]

lemma stay_steps {a : ℕ} (h : Answer raise n (marks b) s 0 y w a) :
    ∃ l d, Route n (marks b) s y w l y d ∧ 0 ≤ d ∧ ∀ j ∈ l, j = (0 : ℤ) := by
  induction h with
  | leaf no => exact ⟨[],0,.stop no,le_rfl,by simp⟩
  | @node y w u i g l v child ih =>
    have he := hit_site l.fire l.hit
    subst y
    obtain ⟨hr,hw,_⟩ := step_bounds g (i-i) l.hit
    obtain ⟨cs,d,hd,hpos,hzero⟩ := ih (i-i) hr
    refine ⟨(i-i)::cs,weight g (i-i) (i-i)+d,.step l.mem l.fire l.hit l.maximal hr ?_,by omega,?_⟩
    · simpa using hd
    · simp only [List.mem_cons,sub_self]
      exact fun j hj => hj.elim id (hzero j)

lemma stay_within (hn : good n) (hr : 0 ≤ r) (k : Cut) (s : Time) (y : ℤ) :
    ∃ l d, (l,y,d) ∈ routes n (marks b) 0 s y ∧
      Within k y r (l,y,d) ∧ 0 ≤ d := by
  obtain ⟨l,d,hl,hp,hz⟩ := stay_steps (flow_answer reads_raise hn (marks b) 0 0 s y)
  refine ⟨l,d,hl,?_,hp⟩
  cases k with
  | start => simpa [Within,distance] using hr
  | path =>
    intro a c he
    have eq : a.sum = 0 := List.sum_eq_zero fun j hj =>
      hz j (by rw [show l = a ++ c from he]; exact List.mem_append_left _ hj)
    simpa [eq,distance] using hr

end TetrominoDeposition.Endgame
