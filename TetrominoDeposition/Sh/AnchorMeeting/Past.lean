/-
Le Chen. T:sh-order. Testing an extra ring using the strict past. Book, Chapters 13 and 20. Adapted
from Cell.PastValues, PastChoices, OpenBefore and MaskReader. Only the retained counts enter the
square rule.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Gain
public import TetrominoDeposition.Sh.AnchorMeeting.Mass

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

variable {p q : Counts} {r s t T v : Time} {i j : ℤ}
  {u : ℝ} {w : Set Time} {l : List ℤ} {K L : Bits}

/-- Counts of an ordinary and a proposed stream need agree only on
which rings occur strictly before the time of the query. -/
def Past (p q : Counts) (t : Time) := ∀ i v, v < t → (ring p i v ↔ ring q i v)

lemma Past.left (h : Past p q t) (hp : good p) (hq : good q)
    (hv : v ≤ t) (hz : 0 < v) (u : ℝ) (j : ℤ) :
    pre u p v j = pre u q v j := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,hz⟩
  apply leftLim_eq_of_tendsto
  refine ((flow_cadlag (reads_step 1) hq (marks full) 0 (initialLine u) j).tendsto_nhdsLT_leftLim v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (height_congr hp hq u b (fun i a ha => h i a
    (ha.trans_lt (lt_of_lt_of_le hb hv))) j).symm

lemma Past.offset (h : Past p q t) (hp : good p) (hq : good q)
    (hv : v ≤ t) (hz : 0 < v) (u : ℝ) (i : ℤ) :
    anchorOffset u v p i = anchorOffset u v q i :=
  congrArg anchorChoice (funext fun c => h.left hp hq hv hz u (i+c))

lemma Past.parent (h : Past p q t) (hp : good p) (hq : good q)
    (hr : ring p i v) (hv : v < t) (ht : t ≤ T) (hs : t ≤ s) (u : ℝ) :
    anchorParents u T p (slotAt p i v) = anchorParents u s q (slotAt q i v) := by
  rw [choice_at_ring hp.1 hr (hv.le.trans ht),
    choice_at_ring hq.1 ((h i v hv).mp hr) (hv.le.trans hs)]
  exact h.offset hp hq hv.le hr.1 u _

lemma Past.follow (h : Past p q t) (hp : good p) (hq : good q)
    (hw : w ⊆ Iio t) (ht : t ≤ T) (hs : t ≤ s)
    (hf : follows p (anchorParents u T p) w i l) :
    follows q (anchorParents u s q) w i l := by
  induction l generalizing i w with
  | nil => exact fun v hv z => hf v hv ((h i v (hw hv)).mpr z)
  | cons c l ih =>
    obtain ⟨v,hv,hr,hl,hc,hf'⟩ := hf
    exact ⟨v,hv,(h i v (hw hv)).mp hr,
      fun j hj z => hl j hj ((h i j (hw hj)).mpr z),
      hc.trans (h.parent hp hq hr (hw hv) ht hs u),ih (fun _ hz => hw hz.1) hf'⟩

lemma Past.site (h : Past p q t) (hp : good p) (hq : good q)
    (ht : t ≤ T) (u : ℝ) (r : Time) (i : ℤ) :
    (selected p (anchorParents u T p) (Ioo r t) i).2.1 = oldRoot u r t q i := by
  have hf := selected_spec hp (legal u T p) (w:=Ioo r t) ⟨t,fun _ hv => hv.2.le⟩ i
  exact congrArg (fun l : List ℤ => i + l.sum)
    (follows_selected (h.follow hp hq (w:=Ioo r t) (fun _ hv => hv.2) ht le_rfl hf)).symm

lemma open_read (hp : good p) (ht : t ≤ T) (u : ℝ) (r : Time) (i : ℤ) :
    readSite u r T false p t i = oldRoot u r t p i :=
  (site_eq hp ht u r false i).trans
    (Past.site (fun _ _ _ => Iff.rfl) hp hp ht u r i)

lemma no_launch (hp : good p) (u : ℝ) (r : Time) (hr : ¬ring p i t) :
    anchorAncestor u r t p i = oldRoot u r t p i := by
  have hf := selected_spec hp (legal u t p) (w:=Ioc r t) ⟨t,fun _ hv => hv.2⟩ i
  have he := before_step (u:=t) hf (fun v hv hv' =>
    lt_of_le_of_ne hv.2 (by rintro rfl; exact hr hv'))
  rw [cut_open] at he
  exact congrArg (fun l : List ℤ => i + l.sum) (follows_selected he).symm

def eligible (u : ℝ) (r t : Time) (n : Counts) (i : ℤ) : Bool :=
  decide (oldRoot u r t n (i + anchorOffset u t n i) = 0)

lemma eligible_iff : eligible u r t p i = true ↔ anchorEligible u r t p i :=
  decide_eq_true_iff

lemma eligible_near (he : eligible u r t p i = true) :
    ∃ j : ℤ, |j-i| ≤ 1 ∧ oldRoot u r t p j = 0 := by
  let c := anchorOffset u t p i
  have hc : c ∈ readers (cell true) := choice_mem (preRow u p t i)
  simp [(cell_data true).2.1] at hc
  exact ⟨i+c,by rw [abs_le]; omega,of_decide_eq_true he⟩

/-- For the split clock construction the original independent marks may
be carried along. No priority or type is used by the decision. -/
def testCandidate (u : ℝ) (r t : Time) (H : ParentHistory) (K : Bits) (i : ℤ) :=
  eligible u r t (maskedHistory H K true).1.1 i

lemma pretest_mask {H : ParentHistory} (hp : good H.1.1) (h : earlierMask H.1.1 t K L)
    (ht : 0 < t) (u : ℝ) (r : Time) (i : ℤ) :
    testCandidate u r t H K i = testCandidate u r t H L i := by
  have he : Past (maskedHistory H K true).1.1 (maskedHistory H L true).1.1 t :=
    fun i a ha => (mask_before (p:=H) hp h i a ha).1
  have hk := masked_good (p:=H) hp K true
  have hl := masked_good (p:=H) hp L true
  have hr (j : ℤ) : oldRoot u r t (maskedHistory H K true).1.1 j =
      oldRoot u r t (maskedHistory H L true).1.1 j := he.site hk hl le_rfl u r j
  simp only [testCandidate,eligible,he.offset hk hl le_rfl ht,hr]

lemma tested_ancestor {H : ParentHistory} (hp : good H.1.1) (u : ℝ) (hrt : r < t)
    (hr : ring (portion true H.1.1 K) i t) :
    testCandidate u r t H K i = true ↔
      anchorAncestor u r t (maskedHistory H K true).1.1 i = 0 := by
  rw [root_ring (masked_good (p:=H) hp K true) u hrt hr]
  exact eligible_iff

end TetrominoDeposition.Sh.Meeting.Box
