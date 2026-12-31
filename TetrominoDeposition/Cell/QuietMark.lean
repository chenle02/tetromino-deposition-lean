/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.QuietTrace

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

lemma visit_offsets_eq (hp : good p.1.1) (hw : w ⊆ Iic t) (hw' : w ⊆ Iic s)
    (h : visits u p w i l) :
    l.map (retainedParents u t p) = l.map (retainedParents u s p) := by
  -- Compare at actual slots. In particular the empty list never
  -- asks the kernel to compare the two functions on all inputs.
  apply List.map_congr_left
  induction l generalizing w i with
  | nil => simp
  | cons z l ih =>
    obtain ⟨v,hv,hr,_,rfl,hl⟩ := h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (retained_rule hp hr (show v ≤ t from hw hv) u).trans
        (retained_rule hp hr (show v ≤ s from hw' hv) u).symm
    exact ih (inter_subset_left.trans hw) (inter_subset_left.trans hw') hl j hj

lemma visit_site_eq (hp : good p.1.1) (hw : w ⊆ Iic t) (hst : s ≤ t)
    (h : visits u p w i l) (g : visits u p (Ioc r s) i l) :
    (selected p.1.1 (retainedParents u t p) w i).2.1 = ancestor u r s p i := by
  have hw' : Ioc r s ⊆ Iic s := fun _ hv => hv.2
  rw [visits_site hp hw h,visit_offsets_eq hp (hw'.trans (Iic_subset_Iic.mpr hst)) hw' g]
  exact (visits_site hp hw' g).symm

lemma quiet_mark (hp : good p.1.1) (u : ℝ) (r : Time) (hst : s ≤ t)
    (hq : ∀ v ∈ Ioc s t, ¬ring p.1.1 i v) :
    ancestor u r t p i = ancestor u r s p i := by
  have hw : Ioc r t ⊆ Iic t := fun _ h => h.2
  obtain ⟨l,h⟩ := visits_exists hp hw u i
  exact visit_site_eq hp hw hst h (restrict_visits h (Ioc_subset_Ioc_right hst)
    (fun _ hv => hv.1) fun v hv hr => le_of_not_gt fun hlt => hq v ⟨hlt,hv.2⟩ hr)

lemma mark_before (hp : good p.1.1) (u : ℝ) (r : Time) (hst : s < t)
    (hq : ∀ v ∈ Ioo s t, ¬ring p.1.1 i v) :
    openOrigin u r t p i = ancestor u r s p i := by
  have hw : Ioo r t ⊆ Iic t := fun _ h => h.2.le
  obtain ⟨l,h⟩ := visits_exists hp hw u i
  exact visit_site_eq hp hw hst.le h (restrict_visits h
    (fun _ hv => ⟨hv.1,hv.2.trans_lt hst⟩)
    (fun _ hv => hv.1) fun v hv hr => le_of_not_gt fun hlt => hq v ⟨hlt,hv.2⟩ hr)

lemma mark_cut (hp : good p.1.1) (u : ℝ) (r : Time) (i : ℤ) :
    ancestor u r r p i = i := by
  have he : visits u p (Ioc r r) i [] := fun _ hv => (hv.1.not_ge hv.2).elim
  exact (visits_site hp (T:=r) (w:=Ioc r r) (fun _ hv => hv.2) he).trans (by simp)

end TetrominoDeposition.Cell
