/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ChoiceInduction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem parentSelection : ParentSelection := by
  refine ⟨parentPaths,?_⟩
  intro n hn b s T h stay R C
  have hc : Legal b C := parents_legal n b s T h stay R
  refine ⟨hc,?_⟩
  intro r t hsr _ ht w inner outer y p H
  have hw : w ⊆ Ioc r T := fun _ hv => ⟨(outer hv).1,(outer hv).2.trans ht⟩
  have hsub : ∀ i ∈ w, Ioo r i ⊆ w :=
    fun _ hi _ hv => inner ⟨hv.1,hv.2.trans_le (outer hi).2⟩
  refine ⟨selected_route hn hc ⟨T,fun _ hv => (hw hv).2⟩
    (fun i hv => ⟨(hw hv).1,hsub i hv⟩) y,?_⟩
  obtain ⟨v,hv⟩ := answer_exists realStep hn (marks b) H (w:=w) (s:=r) (t:=t)
    (fun _ hx => outer hx) y
  obtain ⟨he,hext⟩ := choice_induction (stay:=stay) (R:=R) hn hsr hv hw hsub
  intro q hq
  change offer H p = v at he
  rw [he]
  exact ⟨(max_real hv hn.1).2 (mem_image_of_mem _ hq),hext q hq⟩

end TetrominoDeposition.Cell
