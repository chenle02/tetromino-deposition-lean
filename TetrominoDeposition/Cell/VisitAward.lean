/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.CountAwards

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

lemma last_value (ho : good O.1.1) (hv : v ∈ Ioc r t)
    (hr : ring O.1.1 i v) (hl : ∀ a ∈ Ioc r t, ring O.1.1 i a → a ≤ v)
    (hc : c = proposedOffset u v O i (O.1.2 (slotAt O.1.1 i v)) (O.2 (slotAt O.1.1 i v)))
    (hsv : s < v) (hq : ∀ b ∈ Ioo s v, ¬ring O.1.1 (i+c) b) :
    lineValue u O t i = lineValue u O s (i+c) + (if c = 0 then 1 else 0) ∧
      ancestor u r t O i = ancestor u r s O (i+c) := by
  have h (a) (ha : a ∈ Ioc v t) (hb : ring O.1.1 i a) :=
    ha.1.not_ge (hl a ⟨hv.1.trans ha.1,ha.2⟩ hb)
  have hf : lineValue u O v i = winsRow (priorRow u O v i) c := by
    rw [hc]
    exact line_jump ho hr rfl _ _
  have hg := origin_launch ho u hv.1 hr
  dsimp only at hg
  rw [← hc] at hg
  rw [← line_quiet ho u hv.2 h,quiet_mark ho u r hv.2 h,hg,
    mark_before ho u r hsv hq,hf,winsRow,priorRow,← line_before ho u hsv hq]
  exact ⟨rfl,rfl⟩

lemma AcceptsRepeats.gain (h : AcceptsRepeats u r T Λ O A D X) (ht : t ∈ Icc r T)
    (hm : ancestor u r t O i = 0) (hl : visits u O (Ioc r t) i l)
    (hb : ∀ z ∈ l, z.1 ∈ Λ) :
    lineValue u O t i + repeats O D X r t l ≤ lineValue u A t i := by
  induction l generalizing t i with
  | nil => simpa only [repeats,Nat.cast_zero,add_zero] using (h.compare ht i).1
  | cons z l ih =>
    obtain ⟨v,hv,hr,ht',rfl,hl⟩ := hl
    rw [gap_window hv.2] at hl
    let z := slotAt O.1.1 i v
    let c := proposedOffset u v O i (O.1.2 z) (O.2 z)
    let a := lastVisit O r t l
    obtain ⟨ha,hq,hl'⟩ := visit_gap h.ordinary hv.1 hv.2 hl
    obtain ⟨he,h₀⟩ := last_value h.ordinary hv hr ht' (c:=c) rfl ha.2 hq
    have hm' := h₀.symm.trans hm
    have h₁ := ih ⟨ha.1,ha.2.le.trans (hv.2.trans ht.2)⟩ hm' hl'
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have h₂ := h.awards (hb z (by simp [z])) ha.1 ha.2 (hv.2.trans ht.2)
      hr (z:=z) rfl (c:=c) rfl hq hm'
    have hz : stamp O.1.1 t z = v := (arrival_of_ring h.ordinary.1 hr hv.2).2
    have hw : Ioc r a ⊆ Iic a := fun _ h => h.2
    have hg := repeats_horizon h.ordinary hw hl' (ha.2.le.trans hv.2) D X r
    change lineValue u O t i + repeats O D X r t (z :: l) ≤ _
    rw [he,repeats,hz,hg,Nat.cast_add]
    apply le_trans _ (line_mono h.faster u i hv.2)
    refine le_trans ?_ h₂
    rw [add_comm (repeatsAt _ _ _ _ _ _ : ℝ),← add_assoc,add_right_comm (lineValue u O _ _)]
    exact add_le_add_left (add_le_add_left h₁ _) _

end TetrominoDeposition.Cell
