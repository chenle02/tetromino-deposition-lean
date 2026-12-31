/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.OpenBefore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

lemma cut_open (r t : Time) : Ioc r t ∩ Iio t = Ioo r t := by
  ext i
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

lemma origin_no_launch (hp : good p.1.1) (u : ℝ) (r : Time)
    (hr : ¬ring p.1.1 i t) : ancestor u r t p i = openOrigin u r t p i := by
  have hf := selected_spec hp (retained_legal u t p) (w:=Ioc r t) ⟨t,fun _ hv => hv.2⟩ i
  have he := before_step (u:=t) hf (fun v hv hv' =>
    lt_of_le_of_ne hv.2 (by rintro rfl; exact hr hv'))
  rw [cut_open] at he
  exact congrArg (fun l : List ℤ => i + l.sum) (follows_selected he).symm

lemma origin_launch (hp : good p.1.1) (u : ℝ) (hrt : r < t)
    (hr : ring p.1.1 i t) :
    let z := slotAt p.1.1 i t
    ancestor u r t p i = openOrigin u r t p
      (i + proposedOffset u t p i (p.1.2 z) (p.2 z)) := by
  intro z
  let c := proposedOffset u t p i (p.1.2 z) (p.2 z)
  let C := retainedParents u t p
  let l := (selected p.1.1 C (Ioo r t) (i+c)).1
  have hf : follows p.1.1 C (Ioc r t) i (c::l) := by
    refine ⟨t,⟨hrt,le_rfl⟩,hr,fun _ hv _ => hv.2,(retained_rule hp hr le_rfl u).symm,?_⟩
    rw [cut_open]
    exact selected_spec hp (retained_legal u t p) (w:=Ioo r t) ⟨t,fun _ hv => hv.2.le⟩ _
  change i + (selected p.1.1 C (Ioc r t) i).1.sum = (i+c)+l.sum
  rw [follows_selected hf,List.sum_cons,add_assoc]

end TetrominoDeposition.Cell
