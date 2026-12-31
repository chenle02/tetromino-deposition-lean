/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.CommonLaunch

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

open scoped Topology

lemma ExtendsLine.quiet (h : ExtendsLine u r T O A)
    (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hq : ∀ v ∈ Ioc s t, ¬ring A.1.1 i v)
    (hc : valueCompare u r s O A i) : valueCompare u r t O A i := by
  have ho (v) (hv : v ∈ Ioc s t) (hr : ring O.1.1 i v) :=
    hq v hv (h.keep i v ⟨hrs.trans_lt hv.1,hv.2.trans ht⟩ hr).1
  unfold valueCompare
  rw [← line_quiet h.ordinary u hst ho,← line_quiet h.faster u hst hq,
    quiet_mark h.ordinary u r hst ho,quiet_mark h.faster u r hst hq]
  exact hc

lemma ExtendsLine.prior (h : ExtendsLine u r T O A) (ht : t ∈ Ioc r T)
    (hc : ∀ s ∈ Ico r t, valueCompare u r s O A i) :
    priorCompare u r t O A i := by
  have := nhdsLT_neBot_of_exists_lt ⟨r,ht.1⟩
  obtain ⟨s,hs,hs',hq⟩ := ((lt_mem_nhds ht.1).filter_mono nhdsWithin_le_nhds |>.and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (quiet_left h.faster.1 (marks A.1.2) i t))).exists
  have hq' (v) (hv : v ∈ Ioo s t) (hr : ring A.1.1 i v) :=
    hq v hv (cover_iff.mpr hr)
  have ho (v) (hv : v ∈ Ioo s t) (hr : ring O.1.1 i v) :=
    hq' v hv (h.keep i v ⟨lt_trans hs hv.1,hv.2.le.trans ht.2⟩ hr).1
  have hst : s < t := hs'
  unfold priorCompare
  rw [← line_before h.ordinary u hst ho,← line_before h.faster u hst hq',
    mark_before h.ordinary u r hst ho,mark_before h.faster u r hst hq']
  exact hc s ⟨le_of_lt hs,hst⟩

lemma quiet_at_value (hp : good p.1.1) (ht : 0 < t) (u : ℝ) (hr : ¬ring p.1.1 i t) :
    lineValue u p t i = priorValue u p t i := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨s,hs,hq⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (quiet_left hp.1 (marks p.1.2) i t)).exists
  have he (v) (hv : v ∈ Ioo s t) (h : ring p.1.1 i v) := hq v hv (cover_iff.mpr h)
  have hst : s < t := hs
  refine (line_quiet hp u hst.le ?_).symm.trans (line_before hp u hst he)
  intro v hv ha
  rcases hv.2.eq_or_lt with rfl|hlt
  · exact hr ha
  · exact he v ⟨hv.1,hlt⟩ ha

end TetrominoDeposition.Cell
