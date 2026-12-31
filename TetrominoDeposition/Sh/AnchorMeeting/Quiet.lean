/-
Le Chen. T:sh-order. The selected site between ordinary rings. Book, Chapter 20.
Adapt the quiet-window and visit arguments in Cell.QuietTrace, QuietMark and VisitGaps.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Visits

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting

open Graphical Cell Cell.Retention

variable {O A D p q : Counts} {u : ℝ} {r v s t T a b : Time} {w : Set Time}
  {y i j c : ℤ} {z : Slot} {l m : List Slot} {Λ : Finset ℤ} {X : Bits}

abbrev height (u : ℝ) (p : Counts) (s : Time) := xi 1 p s u

def pre (u : ℝ) (p : Counts) (t : Time) (i : ℤ) := leftLim (fun s => height u p s i) t

def preRow (u : ℝ) (p : Counts) (t : Time) (i : ℤ) : Profile ℝ := fun c => pre u p t (i+c)

def oldRoot (u : ℝ) (r t : Time) (p : Counts) (i : ℤ) :=
  (selected p (anchorParents u t p) (Ioo r t) i).2.1

lemma height_mono (hp : good p) (u : ℝ) (i : ℤ) : Monotone fun t => height u p t i := by
  intro s t hst
  have he : height u p t = run 1 p full s (height u p s) t := run_semi hp zero_le hst
  dsimp only
  rw [he]
  exact run_ge hp hst _ _

lemma le_pre (hp : good p) (u : ℝ) (i : ℤ) (hst : s < t) :
    height u p s i ≤ pre u p t i :=
  (height_mono hp u i).le_leftLim hst

lemma height_jump (hp : good p) (hr : ring p i t) (u : ℝ) :
    height u p t i = preRow u p t i (anchorOffset u t p i) + 1 := by
  have he := (flow_solution (reads_step 1) hp (marks full) 0 (initialLine u)).2.2.2 t hr.1 i
    (cell true) ⟨hr,rfl⟩ 0 (by simp [(cell_data true).1])
  rw [add_zero,choice_step] at he
  exact he

lemma height_offer (hp : good p) (hr : ring p i t) (u : ℝ) (hc : c ∈ readers (cell true)) :
    pre u p t (i+c) + 1 ≤ height u p t i := by
  rw [height_jump hp hr u]
  exact add_le_add_left (choice_extreme (preRow u p t i) c hc).1 _

lemma height_stay (hp : good p) (hr : ring p i t) (u : ℝ) :
    pre u p t i + 1 ≤ height u p t i := by
  simpa using height_offer hp hr u (c:=0) (by decide)

lemma root_ring (hp : good p) (u : ℝ) (hrt : r < t) (hr : ring p i t) :
    anchorAncestor u r t p i = oldRoot u r t p (i + anchorOffset u t p i) := by
  have he := selected_step hp (legal u t p) (w := Ioc r t) bddAbove_Ioc
    (fun _ hv => ⟨hv.1, fun _ hf => ⟨hf.1, hf.2.le.trans hv.2⟩⟩)
    ⟨hrt, le_rfl⟩ hr (fun _ hv _ => hv.2)
  dsimp only at he
  unfold anchorAncestor oldRoot
  rw [he, ← choice_at_ring hp.1 hr le_rfl u]
  rfl

lemma trace_follows (hp : good O) (hw : w ⊆ Iic T) (h : anchorVisits u O w y l) :
    follows O (anchorParents u T O) w y (l.map (anchorParents u T O)) := by
  induction l generalizing w y with
  | nil => exact h
  | cons z l ih =>
    obtain ⟨v,hv,hr,hl,rfl,ht⟩ := h
    rw [List.map_cons]
    refine ⟨v,hv,hr,hl,rfl,?_⟩
    rw [choice_at_ring hp.1 hr (show v ≤ T from hw hv) u]
    exact ih (inter_subset_left.trans hw) ht

lemma height_quiet (hp : good p) (u : ℝ) (hst : s ≤ t)
    (hq : ∀ v ∈ Ioc s t, ¬ring p i v) :
    height u p s i = height u p t i :=
  flow_quiet (reads_step 1) hp 0 (initialLine u) hst fun v hv h => hq v hv (cover_iff.mp h)

lemma height_before (hp : good p) (u : ℝ) (hst : s < t)
    (hq : ∀ v ∈ Ioo s t, ¬ring p i v) :
    height u p s i = pre u p t i := by
  have := nhdsLT_neBot_of_exists_lt ⟨s,hst⟩
  symm
  apply leftLim_eq_of_tendsto
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [self_mem_nhdsWithin,(lt_mem_nhds hst).filter_mono nhdsWithin_le_nhds]
    with v hv hs
  exact (height_quiet hp u (le_of_lt hs) fun w hw => hq w ⟨hw.1,hw.2.trans_lt hv⟩).symm

lemma restrict_trace (h : anchorVisits u p w i l) (hw : Ioc r s ⊆ w)
    (ha : ∀ v ∈ w, r < v) (hq : ∀ v ∈ w, ring p i v → v ≤ s) :
    anchorVisits u p (Ioc r s) i l := by
  cases l with
  | nil => exact fun v hv => h v (hw hv)
  | cons z l =>
    obtain ⟨t,ht,hr,hl,hz,hs⟩ := h
    have he : w ∩ Iio t = Ioc r s ∩ Iio t := by
      ext v
      exact ⟨fun hv => ⟨⟨ha v hv.1,le_trans (le_of_lt hv.2) (hq t ht hr)⟩,hv.2⟩,
        fun hv => ⟨hw hv.1,hv.2⟩⟩
    exact ⟨t,⟨ha t ht,hq t ht hr⟩,hr,fun v hv => hl v (hw hv),hz,he ▸ hs⟩

lemma trace_site (hp : good p) (hw : w ⊆ Iic T)
    (h : anchorVisits u p w i l) :
    (selected p (anchorParents u T p) w i).2.1 =
      i + (l.map (anchorParents u T p)).sum := by
  rw [selected_end,follows_selected (trace_follows hp hw h)]

lemma trace_offsets_eq (hp : good p) (hw : w ⊆ Iic t) (hw' : w ⊆ Iic s)
    (h : anchorVisits u p w i l) :
    l.map (anchorParents u t p) = l.map (anchorParents u s p) := by
  -- Compare at actual slots. In particular the empty list never
  -- asks the kernel to compare the two functions on all inputs.
  apply List.map_congr_left
  induction l generalizing w i with
  | nil => simp
  | cons z l ih =>
    obtain ⟨v,hv,hr,_,rfl,hl⟩ := h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (choice_at_ring hp.1 hr (show v ≤ t from hw hv) u).trans
        (choice_at_ring hp.1 hr (show v ≤ s from hw' hv) u).symm
    exact ih (inter_subset_left.trans hw) (inter_subset_left.trans hw') hl j hj

lemma trace_site_eq (hp : good p) (hw : w ⊆ Iic t) (hst : s ≤ t)
    (h : anchorVisits u p w i l) (g : anchorVisits u p (Ioc r s) i l) :
    (selected p (anchorParents u t p) w i).2.1 = anchorAncestor u r s p i := by
  have hw' : Ioc r s ⊆ Iic s := fun _ hv => hv.2
  rw [trace_site hp hw h,trace_offsets_eq hp (hw'.trans (Iic_subset_Iic.mpr hst)) hw' g]
  exact (trace_site hp hw' g).symm

lemma quiet_root (hp : good p) (u : ℝ) (r : Time) (hst : s ≤ t)
    (hq : ∀ v ∈ Ioc s t, ¬ring p i v) :
    anchorAncestor u r t p i = anchorAncestor u r s p i := by
  have hw : Ioc r t ⊆ Iic t := fun _ h => h.2
  obtain ⟨l,h⟩ := trace_exists hp hw u i
  exact trace_site_eq hp hw hst h (restrict_trace h (Ioc_subset_Ioc_right hst)
    (fun _ hv => hv.1) fun v hv hr => le_of_not_gt fun hlt => hq v ⟨hlt,hv.2⟩ hr)

lemma root_before (hp : good p) (u : ℝ) (r : Time) (hst : s < t)
    (hq : ∀ v ∈ Ioo s t, ¬ring p i v) :
    oldRoot u r t p i = anchorAncestor u r s p i := by
  have hw : Ioo r t ⊆ Iic t := fun _ h => h.2.le
  obtain ⟨l,h⟩ := trace_exists hp hw u i
  exact trace_site_eq hp hw hst.le h (restrict_trace h
    (fun _ hv => ⟨hv.1,hv.2.trans_lt hst⟩)
    (fun _ hv => hv.1) fun v hv hr => le_of_not_gt fun hlt => hq v ⟨hlt,hv.2⟩ hr)

lemma root_cut (hp : good p) (u : ℝ) (r : Time) (i : ℤ) :
    anchorAncestor u r r p i = i := by
  have he : anchorVisits u p (Ioc r r) i [] := fun _ hv => (hv.1.not_ge hv.2).elim
  exact (trace_site hp (T:=r) (w:=Ioc r r) (fun _ hv => hv.2) he).trans (by simp)

lemma trace_horizon (ho : good O) (hw : w ⊆ Iic s) (h : anchorVisits u O w i l)
    (hst : s ≤ t) (r : Time) :
    lastVisit (anchorHistory O) r t l = lastVisit (anchorHistory O) r s l := by
  cases l with
  | nil => rfl
  | cons z l =>
    obtain ⟨v,hv,hr,_,rfl,_⟩ := h
    have hv' : v ≤ s := hw hv
    exact (arrival_of_ring ho.1 hr (hv'.trans hst)).2.trans
      (arrival_of_ring ho.1 hr hv').2.symm

lemma count_horizon (ho : good O) (hw : w ⊆ Iic s) (h : anchorVisits u O w i l)
    (hst : s ≤ t) (D : Counts) (X : Bits) (r : Time) :
    repeats (anchorHistory O) (anchorHistory D) X r t l =
      repeats (anchorHistory O) (anchorHistory D) X r s l := by
  induction l generalizing i w with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨v,hv,hr,_,rfl,hl⟩ := h
    have hv' : v ≤ s := hw hv
    have he := (arrival_of_ring ho.1 hr (hv'.trans hst)).2.trans
      (arrival_of_ring ho.1 hr hv').2.symm
    rw [repeats,repeats,trace_horizon ho (inter_subset_left.trans hw) hl hst,
      ih (inter_subset_left.trans hw) hl]
    exact congrArg (fun b => repeatsAt (anchorHistory O) (anchorHistory D) X (slotAt O i v)
      (lastVisit (anchorHistory O) r s l) b +
      repeats (anchorHistory O) (anchorHistory D) X r s l) he

/-- Read the preceding visit at the chosen input. From that visit
until the present decision the ordinary input has no new rings. -/
lemma trace_gap (ho : good O) (hrv : r < v) (hvt : v ≤ t)
    (h : anchorVisits u O (Ioo r v) i l) :
    let a := lastVisit (anchorHistory O) r t l
    a ∈ Ico r v ∧ (∀ b ∈ Ioo a v, ¬ring O i b) ∧ anchorVisits u O (Ioc r a) i l := by
  intro a
  have hh : a ∈ Ico r v ∧ ∀ b ∈ Ioo r v, ring O i b → b ≤ a := by
    unfold a
    cases l with
    | nil => exact ⟨⟨le_rfl,hrv⟩,fun b hb hr => (h b hb hr).elim⟩
    | cons z l =>
      obtain ⟨s,hs,hr,hl,rfl,_⟩ := h
      have he : lastVisit (anchorHistory O) r t (slotAt O i s :: l) = s :=
        (arrival_of_ring ho.1 hr (hs.2.le.trans hvt)).2
      rw [he]
      exact ⟨⟨hs.1.le,hs.2⟩,hl⟩
  exact ⟨hh.1,fun b hb hr => hb.1.not_ge (hh.2 b ⟨hh.1.1.trans_lt hb.1,hb.2⟩ hr),
    restrict_trace h (fun _ hb => ⟨hb.1,hb.2.trans_lt hh.1.2⟩) (fun _ hb => hb.1) hh.2⟩

end TetrominoDeposition.Sh.Meeting
