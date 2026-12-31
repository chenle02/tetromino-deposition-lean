/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.VisitSlots

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

def indexedVisits (n : Counts) (C : Parents) (T : Time) :
    Set Time → ℤ → List Slot → Prop
  | w, y, [] => ∀ j, ¬atIndex n T w y j
  | w, y, z::l => ∃ k, atIndex n T w y k ∧
      (∀ j, atIndex n T w y j → arrival n y T j ≤ arrival n y T k) ∧
      z = (y,k) ∧ indexedVisits n C T (w ∩ Iio (arrival n y T k)) (y+C z) l

lemma visits_iff (hp : good O.1.1) (hw : w ⊆ Iic T) :
    indexedVisits O.1.1 (retainedParents u T O) T w y l ↔ visits u O w y l := by
  induction l generalizing y w with
  | nil =>
    exact indexed_iff (C:=retainedParents u T O) (l:=[]) (y:=y) hp.1 hw
  | cons z l ih =>
    constructor
    · rintro ⟨k,hv,hl,rfl,ht⟩
      obtain ⟨hr,hk⟩ := arrival_spec hp.1 hv.1
      have he : slotAt O.1.1 y (arrival O.1.1 y T k) = (y,k) := Prod.ext rfl hk
      refine ⟨_,hv.2,hr,?_,he.symm,?_⟩
      · intro v ha hb
        obtain ⟨hj,hj'⟩ := arrival_of_ring hp.1 hb (show v ≤ T from hw ha)
        exact hj'.ge.trans (hl _ ⟨hj,hj'.symm ▸ ha⟩)
      · have hc := retained_rule hp hr (arrival_horizon _ _ _ _) u
        dsimp only at hc
        rw [he] at hc
        rw [← hc]
        exact (ih (inter_subset_left.trans hw)).mp ht
    · rintro ⟨v,hv,hr,hl,rfl,ht⟩
      obtain ⟨hk,he⟩ := arrival_of_ring hp.1 hr (show v ≤ T from hw hv)
      refine ⟨_,⟨hk,he.symm ▸ hv⟩,?_,rfl,?_⟩
      · exact fun j hj => (hl _ hj.2 (arrival_spec hp.1 hj.1).1).trans_eq he.symm
      · rw [he,retained_rule hp hr (show v ≤ T from hw hv) u]
        exact (ih (inter_subset_left.trans hw)).mpr ht

end TetrominoDeposition.Cell
