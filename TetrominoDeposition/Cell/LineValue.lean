/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MeetingTarget
public import TetrominoDeposition.Cell.ClockApplicationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {A : ParentHistory} {s a b : Time} {e d : Bool} {c : ℤ}

def priorValue (u : ℝ) (p : ParentHistory) (t : Time) (i : ℤ) :=
  leftLim (fun s => lineValue u p s i) t

def priorRow (u : ℝ) (p : ParentHistory) (t : Time) (i : ℤ) : Profile ℝ :=
  fun c => priorValue u p t (i+c)

lemma line_mono (hp : good p.1.1) (u : ℝ) (i : ℤ) :
    Monotone fun t => lineValue u p t i := by
  intro s t hst
  obtain ⟨l,q,hq,h₀⟩ := self_route (flow_answer reads_raise hp (marks p.1.2) s 0 t i)
  have he := (profile_max (b:=marks p.1.2) (s:=s) (t:=t) (y:=i) hp (lineValue u p s)).2
    (mem_image_of_mem (offer _) (show (l,i,q) ∈ routes p.1.1 (marks p.1.2) s t i from hq))
  change lineValue u p s i + (q:ℝ) ≤ _ at he
  change lineValue u p s i ≤ flow realStep p.1.1 (marks p.1.2) 0 (initialLine u) t i
  rw [flow_comp reads_real hp _ _ (show (0:Time) ≤ s from bot_le) hst]
  exact (le_add_of_nonneg_right (show (0:ℝ) ≤ q by exact_mod_cast h₀)).trans he

lemma line_prior (hp : good p.1.1) (u : ℝ) (i : ℤ) (hst : s < t) :
    lineValue u p s i ≤ priorValue u p t i :=
  (line_mono hp u i).le_leftLim hst

lemma line_jump (hp : good p.1.1) (hr : ring p.1.1 i t)
    (he : p.1.2 (slotAt p.1.1 i t) = e) (u : ℝ) (d : Bool) :
    lineValue u p t i = winsRow (priorRow u p t i) (proposedOffset u t p i e d) := by
  have h := (flow_solution reads_real hp (marks p.1.2) 0 (initialLine u)).2.2.2 t hr.1 i
    (cell e) ⟨hr,congrArg cell he⟩ 0 (by simp [(cell_data e).1])
  rw [add_zero] at h
  have hrank := move_ranked (E:=e) (S:=true) (R:=d)
    (v:=priorRow u p t i) (f:=priorRow u p t i) (fun _ _ => rfl)
  exact h.trans (hrank.2.1.symm.trans (real_cell_score _ _ hrank.1))

lemma line_offer (hp : good p.1.1) (hr : ring p.1.1 i t)
    (he : p.1.2 (slotAt p.1.1 i t) = e) (u : ℝ) (hc : c ∈ readers (cell e)) :
    priorValue u p t (i+c) + (if c = 0 then 1 else 0) ≤ lineValue u p t i := by
  rw [line_jump hp hr he u false]
  exact (row_priority e true false (priorRow u p t i) hc).1

lemma line_stay (hp : good p.1.1) (hr : ring p.1.1 i t) (u : ℝ) :
    priorValue u p t i + 1 ≤ lineValue u p t i := by
  simpa using line_offer hp hr rfl u (c:=0) (by rw [(cell_data _).2.1]; split <;> simp)

end TetrominoDeposition.Cell
