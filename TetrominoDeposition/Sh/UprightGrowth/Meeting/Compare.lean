/- Le Chen. I1 L1–L2. Adapted from Sh/AnchorMeeting/Compare. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightGrowth.Meeting.Quiet

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Growth.Meeting

open Graphical Cell Cell.Retention

variable {O A D p q : Counts} {u : ℝ} {r v s t T a b : Time} {w : Set Time}
  {y i j c : ℤ} {z : Slot} {l m : List Slot} {Λ : Finset ℤ} {X : Bits}

lemma height_congr (hp : good p) (hq : good q) (u : ℝ) (t : Time)
    (h : ∀ i, ∀ s ≤ t, ring p i s ↔ ring q i s) (j : ℤ) :
    height u p t j = height u q t j := by
  obtain ⟨k,hk⟩ := hp.2 0 t zero_le j
  refine local_flow (reads_step (3/4)) hp (marks full) 0 t zero_le j (k+1) hk
    _ (marks full) _ _ hq (fun _ _ => rfl) ?_ t ⟨zero_le,le_rfl⟩
  intro i _ s hs g
  exact and_congr (h i s hs.2) Iff.rfl

/-- If the new leftmost winner received no increase, it already
won before the other offers increased. -/
lemma stable_choice (f g : Profile ℝ)
    (h : ∀ c ∈ readers (cell true), f c ≤ g c)
    (he : f (barChoice g) = g (barChoice g)) : barChoice f = barChoice g := by
  have a := choice_extreme f _ (choice_mem g)
  have b := choice_extreme g _ (choice_mem f)
  have hc := add_le_add_left (h _ (choice_mem f)) (fee (barChoice f))
  have he' := congrArg (fun x : ℝ => x + fee (barChoice g)) he
  have eq := a.1.antisymm ((hc.trans b.1).trans_eq he'.symm)
  exact le_antisymm (a.2 eq) (b.2 (b.1.antisymm (he'.symm.le.trans (eq.le.trans hc))))

def preComp (u : ℝ) (r t : Time) (O A : Counts) (i : ℤ) : Prop :=
  pre u O t i ≤ pre u A t i ∧
    (oldRoot u r t O i = 0 ∨ pre u O t i < pre u A t i → oldRoot u r t A i = 0)

def postComp (u : ℝ) (r t : Time) (O A : Counts) (i : ℤ) : Prop :=
  height u O t i ≤ height u A t i ∧
    (barAncestor u r t O i = 0 ∨ height u O t i < height u A t i →
      barAncestor u r t A i = 0)

def rowComp (u : ℝ) (r t : Time) (O A : Counts) (i : ℤ) : Prop :=
  ∀ c ∈ readers (cell true), preComp u r t O A (i+c)

lemma rowComp.dom (h : rowComp u r t O A i) :
    ∀ c ∈ readers (cell true), preRow u O t i c ≤ preRow u A t i c :=
  fun c hc => (h c hc).1

lemma rowComp.inherits (h : rowComp u r t O A i) (he : barEligible u r t O i) :
    barEligible u r t A i := by
  let c := barOffset u t A i
  have hc : c ∈ readers (cell true) := choice_mem _
  apply (h c hc).2
  rcases (h.dom c hc).eq_or_lt with eq|lt
  · have hs : barOffset u t O i = c := stable_choice _ _ h.dom eq
    exact Or.inl (hs ▸ (show oldRoot u r t O (i + barOffset u t O i) = 0 from he))
  exact Or.inr lt

lemma compare_ring (h : rowComp u r t O A i)
    (ho : good O) (ha : good A) (hrt : r < t) (h₁ : ring O i t) (h₂ : ring A i t) :
    postComp u r t O A i := by
  let f := preRow u O t i
  let g := preRow u A t i
  have hx := choice_mem f
  have hy := choice_mem g
  constructor
  · rw [height_jump ho h₁, height_jump ha h₂]
    exact (add_le_add_left (h.dom _ hx) _).trans (choice_extreme g _ hx).1
  rw [root_ring ho u hrt h₁, root_ring ha u hrt h₂]
  rintro (hm|hlt)
  · exact h.inherits hm
  · rw [height_jump ho h₁, height_jump ha h₂] at hlt
    have hl : f (barChoice g) < g (barChoice g) :=
      lt_of_add_lt_add_right ((choice_extreme f _ hy).1.trans_lt hlt)
    exact (h _ hy).2 (Or.inr hl)

/-- These conditions continue to hold after the acceptance rule stops. -/
structure Extension (u : ℝ) (r T : Time) (O A : Counts) : Prop where
  ordinary : good O
  faster : good A
  start : ∀ i, height u O r i = height u A r i
  keep : ∀ i t, t ∈ Ioc r T → ring O i t → ring A i t
  extra : ∀ i t, t ∈ Ioc r T → ring A i t → ¬ring O i t → barAncestor u r t A i = 0

lemma Extension.quiet (h : Extension u r T O A)
    (hrs : r ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hq : ∀ v ∈ Ioc s t, ¬ring A i v)
    (hc : postComp u r s O A i) : postComp u r t O A i := by
  have ho (v) (hv : v ∈ Ioc s t) (hr : ring O i v) :=
    hq v hv (h.keep i v ⟨hrs.trans_lt hv.1,hv.2.trans ht⟩ hr)
  unfold postComp
  rw [← height_quiet h.ordinary u hst ho,← height_quiet h.faster u hst hq,
    quiet_root h.ordinary u r hst ho,quiet_root h.faster u r hst hq]
  exact hc

lemma Extension.prior (h : Extension u r T O A) (ht : t ∈ Ioc r T)
    (hc : ∀ s ∈ Ico r t, postComp u r s O A i) :
    preComp u r t O A i := by
  have := nhdsLT_neBot_of_exists_lt ⟨r,ht.1⟩
  obtain ⟨s,hs,hs',hq⟩ := ((lt_mem_nhds ht.1).filter_mono nhdsWithin_le_nhds |>.and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (quiet_left h.faster.1 (marks full) i t))).exists
  have hq' (v) (hv : v ∈ Ioo s t) (hr : ring A i v) :=
    hq v hv (cover_iff.mpr hr)
  have ho (v) (hv : v ∈ Ioo s t) (hr : ring O i v) :=
    hq' v hv (h.keep i v ⟨lt_trans hs hv.1,hv.2.le.trans ht.2⟩ hr)
  have hst : s < t := hs'
  unfold preComp
  rw [← height_before h.ordinary u hst ho,← height_before h.faster u hst hq',
    root_before h.ordinary u r hst ho,root_before h.faster u r hst hq']
  exact hc s ⟨le_of_lt hs,hst⟩

lemma height_no_ring (hp : good p) (ht : 0 < t) (u : ℝ) (hr : ¬ring p i t) :
    height u p t i = pre u p t i := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨s,hs,hq⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (quiet_left hp.1 (marks full) i t)).exists
  have he (v) (hv : v ∈ Ioo s t) (h : ring p i v) := hq v hv (cover_iff.mpr h)
  have hst : s < t := hs
  refine (height_quiet hp u hst.le ?_).symm.trans (height_before hp u hst he)
  intro v hv ha
  rcases hv.2.eq_or_lt with rfl|hlt
  · exact hr ha
  · exact he v ⟨hv.1,hlt⟩ ha

lemma Extension.step (h : Extension u r T O A)
    (hv : v ∈ Ioc r T) (hr : ring A i v)
    (hc : rowComp u r v O A i) : postComp u r v O A i := by
  by_cases ho : ring O i v
  · exact compare_ring hc h.ordinary h.faster hv.1 ho hr
  refine ⟨?_,fun _ => h.extra i v hv hr ho⟩
  have he := (hc 0 (by decide)).1
  rw [add_zero] at he
  rw [height_no_ring h.ordinary hr.1 u ho]
  exact he.trans ((le_add_of_nonneg_right zero_le_one).trans (height_stay h.faster hr u))

/-- Induction on the search depth of the enlarged history.
At an extra ring the mark comes from the acceptance test itself. -/
lemma Extension.bounded (h : Extension u r T O A)
    (ht : t ∈ Icc r T) (k : ℕ) (hk : ¬chain A r k i (Ioc r t)) :
    postComp u r t O A i := by
  induction k generalizing t i with
  | zero => exact (hk trivial).elim
  | succ k ih =>
    rcases parent_last h.faster.1 full (w:=Ioc r t) ⟨t,fun _ hv => hv.2⟩ i with
      hq|⟨v,hv,hr,hl⟩
    · apply h.quiet le_rfl ht.1 ht.2 hq
      simp [postComp,h.start,root_cut h.ordinary,root_cut h.faster]
    have hvT : v ∈ Ioc r T := ⟨hv.1,hv.2.trans ht.2⟩
    apply h.quiet hv.1.le hv.2 ht.2
      (fun s hs hx => hs.1.not_ge (hl s ⟨hv.1.trans hs.1,hs.2⟩ hx))
    apply h.step hvT hr
    intro c hc
    simp [(cell_data true).2.1] at hc
    apply h.prior hvT
    intro s hs
    apply ih ⟨hs.1,hs.2.le.trans hvT.2⟩
    intro f
    refine hk ⟨v,hv,0,by decide,by simpa using hr,c,by simp; omega,?_⟩
    rw [sub_zero]
    exact chain_mono f (fun _ ha => ⟨ha.1,ha.2.trans_lt hs.2⟩)

lemma Extension.compare (h : Extension u r T O A) (ht : t ∈ Icc r T)
    (i : ℤ) : postComp u r t O A i := by
  obtain ⟨k,hk⟩ := h.faster.2 r t ht.1 i
  exact h.bounded ht _ hk

lemma Extension.eligible (h : Extension u r T O A) (ht : t ∈ Ioc r T)
    (he : barEligible u r t O i) : barEligible u r t A i := by
  have hc : rowComp u r t O A i := fun _ _ =>
    h.prior ht fun s hs => h.compare ⟨hs.1,hs.2.le.trans ht.2⟩ _
  exact hc.inherits he

end TetrominoDeposition.Sh.Upright.Growth.Meeting
