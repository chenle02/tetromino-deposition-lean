/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.VisitGaps
public import TetrominoDeposition.Cell.AcceptRepeats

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

lemma gap_test (ho : good O.1.1) (ha : a ∈ Ioo s v)
    (hc : c = proposedOffset u v O i e d)
    (hq : ∀ b ∈ Ioo s v, ¬ring O.1.1 (i+c) b)
    (hm : ancestor u r s O (i+c) = 0) :
    eligible u r a O i e d = true := by
  have hqa (b) (hb : b ∈ Ioo s a) := hq b ⟨hb.1,hb.2.trans ha.2⟩
  have hj : priorRow u O a i c = priorRow u O v i c :=
    (line_before ho u ha.1 hqa).symm.trans (line_before ho u (ha.1.trans ha.2) hq)
  have he : proposedOffset u a O i e d = c := by
    apply Eq.trans _ hc.symm
    apply stable_move e d (priorRow u O a i) (priorRow u O v i)
    · intro j _
      exact ((line_mono ho u (i+j)).leftLim_le le_rfl).trans (line_prior ho u _ ha.2)
    rw [hc] at hj
    exact hj
  unfold eligible
  rw [he,mark_before ho u r ha.1 hqa,hm]
  simp

def matchSet (O D : ParentHistory) (X : Bits) (z : Slot) (s v : Time) : Finset ℕ :=
  (Finset.Ico (D.1.1 z.1 s) (D.1.1 z.1 v)).filter fun j =>
    D.1.2 (z.1,j) = O.1.2 z ∧ D.2 (z.1,j) = O.2 z ∧ X (z.1,j) = true

lemma AcceptsRepeats.match_time (h : AcceptsRepeats u r T Λ O A D X)
    (hi : i ∈ Λ) (hs : r ≤ s) (hv : v ≤ T) (hr : ring O.1.1 i v)
    (hz : z = slotAt O.1.1 i v)
    (hc : c = proposedOffset u v O i (O.1.2 z) (O.2 z))
    (hq : ∀ b ∈ Ioo s v, ¬ring O.1.1 (i+c) b)
    (hm : ancestor u r s O (i+c) = 0)
    (k : ℕ) (hk : k ∈ matchSet O D X z s v) :
    let a := arrival D.1.1 i v k
    a ∈ Ioo s v ∧ ring A.1.1 i a ∧ A.1.2 (slotAt A.1.1 i a) = O.1.2 z := by
  intro a
  obtain ⟨hk',he,hd,hx⟩ := Finset.mem_filter.mp hk
  have hz' : z.1 = i := congrArg Prod.fst hz
  rw [hz'] at hk' he hd hx
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk'
  obtain ⟨ha,hk''⟩ := arrival_spec h.discarded.1 hu
  have hav : a < v :=
    lt_of_le_of_ne (arrival_horizon _ _ _ _) fun eq => h.separate i v hr (eq ▸ ha)
  have hat : a ∈ Ioo s v := ⟨before_arrival h.discarded.1 hu hl,hav⟩
  have hs' : slotAt D.1.1 i a = (i,k) := Prod.ext rfl hk''
  have hb := h.accepts i hi a ⟨hs.trans_lt hat.1,hav.le.trans hv⟩ ha
  dsimp only at hb
  rw [hs',he,hd] at hb
  exact ⟨hat,hb hx (gap_test h.ordinary hat hc hq hm)⟩

end TetrominoDeposition.Cell
