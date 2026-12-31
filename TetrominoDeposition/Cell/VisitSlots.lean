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

lemma visits_unique (h : visits u O w y l) (g : visits u O w y m) : l = m := by
  induction l generalizing w y m with
  | nil =>
    cases m with
    | nil => rfl
    | cons z m =>
      obtain ⟨v,hv,hr,_⟩ := g
      exact (h v hv hr).elim
  | cons z l ih =>
    obtain ⟨v,hv,hr,hv',rfl,ht⟩ := h
    cases m with
    | nil => exact (g v hv hr).elim
    | cons z m =>
      obtain ⟨s,hs,hq,hs',rfl,hu⟩ := g
      obtain rfl := (hv' s hs hq).antisymm (hs' v hv hr)
      rw [ih ht hu]

lemma visits_from_word (hp : good O.1.1) (hw : w ⊆ Iic T)
    {a : List ℤ} (h : follows O.1.1 (retainedParents u T O) w y a) :
    ∃ l, visits u O w y l := by
  induction a generalizing w y with
  | nil => exact ⟨[],h⟩
  | cons c a ih =>
    obtain ⟨t,hv,hr,hs,hc,ht⟩ := h
    have he := hc.trans (retained_rule hp hr (show t ≤ T from hw hv) u)
    obtain ⟨l,hl⟩ := ih (inter_subset_left.trans hw) ht
    refine ⟨slotAt O.1.1 y t :: l,t,hv,hr,hs,rfl,?_⟩
    rw [← he]
    exact hl

lemma visits_exists (hp : good O.1.1) (hw : w ⊆ Iic T) (u : ℝ) (y : ℤ) :
    ∃ l, visits u O w y l :=
  visits_from_word hp hw (selected_spec hp (retained_legal u T O) ⟨T,fun _ h => hw h⟩ y)

lemma visits_follows (hp : good O.1.1) (hw : w ⊆ Iic T) (h : visits u O w y l) :
    follows O.1.1 (retainedParents u T O) w y (l.map (retainedParents u T O)) := by
  induction l generalizing w y with
  | nil => exact h
  | cons z l ih =>
    obtain ⟨v,hv,hr,hl,rfl,ht⟩ := h
    rw [List.map_cons]
    refine ⟨v,hv,hr,hl,rfl,?_⟩
    rw [retained_rule hp hr (show v ≤ T from hw hv) u]
    exact ih (inter_subset_left.trans hw) ht

end TetrominoDeposition.Cell
