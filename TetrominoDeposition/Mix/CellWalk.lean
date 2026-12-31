/-
Le Chen. The chosen path over one unit of time: either no sticky launch at its output, or a
wait of length 1/M below a sticky visit, or two launches at neighbouring sites within 1/M.
Deterministic part of L:power-waits. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.StickyLegs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

/-- All the sites from y towards z, without z itself, launch between s and t. -/
def reach (n : Counts) (s t : Time) (y z : ℤ) : Prop :=
  ∀ i, (y ≤ i ∧ i < z ∨ z < i ∧ i ≤ y) → n i s < n i t

/-- A launch at y close to the bottom of the cell or to a launch below at a neighbour. -/
def crowded (n : Counts) (s t κ : Time) (y : ℤ) : Prop :=
  ∃ v ∈ Ioc s t, ring n y v ∧
    (v ≤ s + κ ∨ ∃ c ∈ ({-1,0,1} : Finset ℤ), ∃ a ∈ Ioo s v, ring n (y+c) a ∧ v ≤ a + κ)

variable {O : ParentHistory} {n : Counts} {u : ℝ} {r s t v T κ : Time} {i y z c : ℤ}
  {l : List Slot}

def waitLength (O : ParentHistory) (r T : Time) (l : List Slot) : Time :=
  legLength (stickyLegs O r T l)

lemma count_ring (hn : regular n) (hv : v ∈ Ioc s t) (hr : ring n i v) : n i s < n i t :=
  (((hn i).2.1.le_leftLim hv.1).trans_lt hr.2).trans_le ((hn i).2.1 hv.2)

lemma ring_count (hn : regular n) (h : n i s < n i t) : ∃ v ∈ Ioc s t, ring n i v :=
  ⟨arrival n i t (n i s),⟨before_arrival hn h le_rfl,arrival_horizon _ _ _ _⟩,
    (arrival_spec hn h).1⟩

lemma reach_self (n : Counts) (s t : Time) (y : ℤ) : reach n s t y y := by
  intro i hi
  omega

lemma reach_step (hn : regular n) (hy : n y s < n y t) (hc : c ∈ ({-1,0,1} : Finset ℤ))
    (hv : v ≤ t) (h : reach n s v (y+c) z) : reach n s t y z := by
  intro i hi
  by_cases he : i = y
  · exact he ▸ hy
  refine (h i ?_).trans_le ((hn i).2.1 hv)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  omega

lemma offset_near (u : ℝ) (t : Time) (O : ParentHistory) (i : ℤ) (E R : Bool) :
    proposedOffset u t O i E R ∈ ({-1,0,1} : Finset ℤ) := by
  have h : proposedOffset u t O i E R ∈ readers (cell E) := best_legal _ _ _ _
  rw [(cell_data _).2.1] at h
  cases E
  · simp at h
    simp [h]
  · exact h

/-- Follow the path down from its first visit v, but not below s. -/
lemma below_visit (ho : good O.1.1) (hs : s ∈ Ico r v) (hvT : v ≤ T)
    (h : visits u O (Ioo r v) i l) :
    ∃ q ∈ Ico s v, lastVisit O r T l ≤ q ∧ visits u O (Ioc r q) i l := by
  obtain ⟨ha,hq,_⟩ := visit_gap ho (hs.1.trans_lt hs.2) hvT h
  refine ⟨max s (lastVisit O r T l),⟨le_max_left _ _,max_lt hs.2 ha.2⟩,le_max_right _ _,
    restrict_visits h (fun _ hb => ⟨hb.1,hb.2.trans_lt (max_lt hs.2 ha.2)⟩)
      (fun _ hb => hb.1) fun b hb hr => ?_⟩
  exact le_of_not_gt fun hlt => hq b ⟨(le_max_right _ _).trans_lt hlt,hb.2⟩ hr

lemma waitLength_tail (O : ParentHistory) (r T : Time) (z : Slot) (l : List Slot) :
    waitLength O r T l ≤ waitLength O r T (z::l) := le_add_self

lemma waitLength_sticky (z : Slot) (h : O.1.2 z = true) :
    waitLength O r T (z::l) = (stamp O.1.1 T z - lastVisit O r T l) + waitLength O r T l := by
  simp [waitLength,stickyLegs,stickyLeg,legLength,h]

/-- The path reaches some site at the time s, and nothing is lost in the waits. -/
lemma walk_down (ho : good O.1.1) (hs : s ∈ Icc r t) (htT : t ≤ T)
    (h : visits u O (Ioc r t) y l) :
    ∃ z m, visits u O (Ioc r s) z m ∧ reach O.1.1 s t y z ∧
      waitLength O r T m ≤ waitLength O r T l := by
  induction l generalizing t y with
  | nil => exact ⟨y,[],fun v hv => h v ⟨hv.1,hv.2.trans hs.2⟩,reach_self _ _ _ _,le_rfl⟩
  | cons z l ih =>
    have h₀ := h
    obtain ⟨v,hv,hr,hm,rfl,hl⟩ := h
    rcases le_or_gt v s with hvs|hvs
    · exact ⟨y,_,restrict_visits h₀ (Ioc_subset_Ioc_right hs.2) (fun _ hb => hb.1)
        fun b hb hr' => (hm b hb hr').trans hvs,reach_self _ _ _ _,le_rfl⟩
    rw [gap_window hv.2] at hl
    obtain ⟨q,hq,_,hl⟩ := below_visit ho ⟨hs.1,hvs⟩ (hv.2.trans htT) hl
    obtain ⟨z,m,hz,hre,hw⟩ := ih ⟨hs.1,hq.1⟩ (hq.2.le.trans (hv.2.trans htT)) hl
    exact ⟨z,m,hz,reach_step ho.1 (count_ring ho.1 ⟨hvs,hv.2⟩ hr) (offset_near _ _ _ _ _ _)
      (hq.2.le.trans hv.2) hre,hw.trans (waitLength_tail _ _ _ _ _)⟩

lemma supported_offset (u : ℝ) (t : Time) (O : ParentHistory) (i : ℤ) (R : Bool) :
    proposedOffset u t O i false R = 0 := by
  have h : proposedOffset u t O i false R ∈ readers (cell false) := best_legal _ _ _ _
  rw [(cell_data _).2.1] at h
  simpa using h

/-- Without a sticky launch at y the path stays at y. -/
lemma walk_stay (ho : good O.1.1) (hs : s ∈ Icc r t) (htT : t ≤ T)
    (h : visits u O (Ioc r t) y l)
    (hy : ∀ v ∈ Ioc s t, ring O.1.1 y v → O.1.2 (slotAt O.1.1 y v) = false) :
    ∃ m, visits u O (Ioc r s) y m ∧ waitLength O r T m ≤ waitLength O r T l := by
  induction l generalizing t with
  | nil => exact ⟨[],fun v hv => h v ⟨hv.1,hv.2.trans hs.2⟩,le_rfl⟩
  | cons z l ih =>
    have h₀ := h
    obtain ⟨v,hv,hr,hm,rfl,hl⟩ := h
    rcases le_or_gt v s with hvs|hvs
    · exact ⟨_,restrict_visits h₀ (Ioc_subset_Ioc_right hs.2) (fun _ hb => hb.1)
        fun b hb hr' => (hm b hb hr').trans hvs,le_rfl⟩
    rw [gap_window hv.2,hy v ⟨hvs,hv.2⟩ hr,supported_offset,add_zero] at hl
    obtain ⟨q,hq,_,hl⟩ := below_visit ho ⟨hs.1,hvs⟩ (hv.2.trans htT) hl
    obtain ⟨m,hz,hw⟩ := ih ⟨hs.1,hq.1⟩ (hq.2.le.trans (hv.2.trans htT)) hl
      fun b hb => hy b ⟨hb.1,hb.2.trans (hq.2.le.trans hv.2)⟩
    exact ⟨m,hz,hw.trans (waitLength_tail _ _ _ _ _)⟩

/-- With a sticky launch at y, and no crowd, the path waits at least κ in this cell. -/
lemma walk_wait (ho : good O.1.1) (hs : s ∈ Icc r t) (htT : t ≤ T)
    (h : visits u O (Ioc r t) y l) {q : Time} (hq : q ∈ Ioc s t) (hr : ring O.1.1 y q)
    (he : O.1.2 (slotAt O.1.1 y q) = true) {τ : Time} (htτ : t ≤ τ)
    (hc : ¬crowded O.1.1 s τ κ y) :
    ∃ z m, visits u O (Ioc r s) z m ∧ reach O.1.1 s t y z ∧
      waitLength O r T m + κ ≤ waitLength O r T l := by
  induction l generalizing t with
  | nil => exact (h q ⟨hs.1.trans_lt hq.1,hq.2⟩ hr).elim
  | cons z l ih =>
    obtain ⟨v,hv,hr',hm,rfl,hl⟩ := h
    have hqv := hm q ⟨hs.1.trans_lt hq.1,hq.2⟩ hr
    have hsv := hq.1.trans_le hqv
    have hvT := hv.2.trans htT
    rw [gap_window hv.2] at hl
    have hy := count_ring ho.1 ⟨hsv,hv.2⟩ hr'
    by_cases hk : O.1.2 (slotAt O.1.1 y v) = true
    · obtain ⟨p,hp,_,hl'⟩ := below_visit ho ⟨hs.1,hsv⟩ hvT hl
      obtain ⟨z,m,hz,hre,hw⟩ := walk_down ho ⟨hs.1,hp.1⟩ (hp.2.le.trans hvT) hl'
      refine ⟨z,m,hz,reach_step ho.1 hy (offset_near _ _ _ _ _ _) (hp.2.le.trans hv.2) hre,?_⟩
      rw [waitLength_sticky _ hk,show stamp O.1.1 T (slotAt O.1.1 y v) = v from
        (arrival_of_ring ho.1 hr' hvT).2,add_comm]
      refine add_le_add (le_tsub_of_add_le_left ?_) hw
      have hbot : s + κ < v := lt_of_not_ge fun hle =>
        hc ⟨v,⟨hsv,hv.2.trans htτ⟩,hr',Or.inl hle⟩
      cases l with
      | nil => exact (add_le_add_left hs.1 κ).trans hbot.le
      | cons x l =>
        obtain ⟨a,ha,hra,_,rfl,_⟩ := hl
        change stamp O.1.1 T (slotAt O.1.1 _ a) + κ ≤ v
        rw [show stamp O.1.1 T (slotAt O.1.1 _ a) = a from
          (arrival_of_ring ho.1 hra (ha.2.le.trans hvT)).2]
        rcases le_or_gt a s with has|has
        · exact (add_le_add_left has κ).trans hbot.le
        exact le_of_not_ge fun hle => hc ⟨v,⟨hsv,hv.2.trans htτ⟩,hr',Or.inr
          ⟨_,offset_near _ _ _ _ _ _,a,⟨has,ha.2⟩,hra,hle⟩⟩
    · have hf : O.1.2 (slotAt O.1.1 y v) = false := Bool.eq_false_iff.mpr hk
      rw [hf,supported_offset,add_zero] at hl
      have hlt : q < v := lt_of_le_of_ne hqv fun e => hk (e ▸ he)
      obtain ⟨p,hp,_,hl'⟩ := below_visit ho ⟨hs.1.trans hq.1.le,hlt⟩ hvT hl
      obtain ⟨z,m,hz,hre,hw⟩ := ih ⟨hs.1,hq.1.le.trans hp.1⟩ (hp.2.le.trans hvT) hl'
        ⟨hq.1,hp.1⟩ (hp.2.le.trans (hv.2.trans htτ))
      exact ⟨z,m,hz,fun i hi => (hre i hi).trans_le ((ho.1 i).2.1 (hp.2.le.trans hv.2)),
        hw.trans (waitLength_tail _ _ _ _ _)⟩

end TetrominoDeposition.Mix
