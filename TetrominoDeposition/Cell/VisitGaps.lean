/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.QuietMark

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

variable {Λ : Finset ℤ} {x : TrialField} {δ : unitInterval} {J F G : List Slot}
  {K M X : Bits}

lemma visit_horizon (ho : good O.1.1) (hw : w ⊆ Iic s) (h : visits u O w i l)
    (hst : s ≤ t) (r : Time) :
    lastVisit O r t l = lastVisit O r s l := by
  cases l with
  | nil => rfl
  | cons z l =>
    obtain ⟨v,hv,hr,_,rfl,_⟩ := h
    have hv' : v ≤ s := hw hv
    exact (arrival_of_ring ho.1 hr (hv'.trans hst)).2.trans
      (arrival_of_ring ho.1 hr hv').2.symm

lemma repeats_horizon (ho : good O.1.1) (hw : w ⊆ Iic s) (h : visits u O w i l)
    (hst : s ≤ t) (D : ParentHistory) (X : Bits) (r : Time) :
    repeats O D X r t l = repeats O D X r s l := by
  induction l generalizing i w with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨v,hv,hr,_,rfl,hl⟩ := h
    have hv' : v ≤ s := hw hv
    have he := (arrival_of_ring ho.1 hr (hv'.trans hst)).2.trans
      (arrival_of_ring ho.1 hr hv').2.symm
    rw [repeats,repeats,visit_horizon ho (inter_subset_left.trans hw) hl hst,
      ih (inter_subset_left.trans hw) hl]
    exact congrArg (fun b => repeatsAt O D X (slotAt O.1.1 i v) (lastVisit O r s l) b +
      repeats O D X r s l) he

lemma visit_gap (ho : good O.1.1) (hrv : r < v) (hvt : v ≤ t)
    (h : visits u O (Ioo r v) i l) :
    let a := lastVisit O r t l
    a ∈ Ico r v ∧ (∀ b ∈ Ioo a v, ¬ring O.1.1 i b) ∧ visits u O (Ioc r a) i l := by
  intro a
  have hh : a ∈ Ico r v ∧ ∀ b ∈ Ioo r v, ring O.1.1 i b → b ≤ a := by
    unfold a
    cases l with
    | nil => exact ⟨⟨le_rfl,hrv⟩,fun b hb hr => (h b hb hr).elim⟩
    | cons z l =>
      obtain ⟨s,hs,hr,hl,rfl,_⟩ := h
      have he : lastVisit O r t (slotAt O.1.1 i s :: l) = s :=
        (arrival_of_ring ho.1 hr (hs.2.le.trans hvt)).2
      rw [he]
      exact ⟨⟨hs.1.le,hs.2⟩,hl⟩
  exact ⟨hh.1,fun b hb hr => hb.1.not_ge (hh.2 b ⟨hh.1.1.trans_lt hb.1,hb.2⟩ hr),
    restrict_visits h (fun _ hb => ⟨hb.1,hb.2.trans_lt hh.1.2⟩) (fun _ hb => hb.1) hh.2⟩

lemma gap_window (hvt : v ≤ t) : Ioc r t ∩ Iio v = Ioo r v := by
  ext b
  exact ⟨fun hb => ⟨hb.1.1,hb.2⟩,fun hb => ⟨⟨hb.1,hb.2.le.trans hvt⟩,hb.2⟩⟩

end TetrominoDeposition.Cell
