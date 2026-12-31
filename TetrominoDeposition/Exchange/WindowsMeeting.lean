/-
Le Chen. The two inserted tests of Y agree. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WindowsInsert

@[expose] public section
noncomputable section

open Function Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Windows

open Shells PriceSample
open Graphical (Counts good Time ring)

variable {X : Cell.AxisZ} {a a' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {s s' : System} {V : WindowPair}
  {A : Bool → ℝ} {H L t ρ : ℝ} {l i x m w : ℤ} {J : Bool} {p g : History}

/-! ### Best steps at the cut -/

/-- The step from i to x has the best score among all steps at the launch l. -/
def Top (a : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l i x : ℤ) (ρ : ℝ) : Prop :=
  Cross l i x ρ ∧ a i ≠ ⊥ ∧ ∀ i' x' ρ', Cross l i' x' ρ' →
    a i' + ((ρ'+h x':ℝ):WithBot ℝ) ≤ a i + ((ρ+h x:ℝ):WithBot ℝ)

def front (a : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l : ℤ) : Set ℤ := {i | ∃ x ρ, Top a h l i x ρ}
def back (a : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l : ℤ) : Set ℤ := {x | ∃ i ρ, Top a h l i x ρ}

lemma top_const (c : ℝ) : Top (fun i => a i + (c:WithBot ℝ)) h l i x ρ ↔ Top a h l i x ρ := by
  have e (r y : WithBot ℝ) : r + (c:WithBot ℝ) + y = r + y + (c:WithBot ℝ) := add_right_comm _ _ _
  simp only [Top,e,add_le_iff]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  simp [WithBot.add_eq_bot]

lemma top_near_one (hl : l = 0 ∨ l = 1) (n : Near t a a' h h')
    (hw : ∃ i x ρ, Cross l i x ρ ∧ (t:WithBot ℝ) < a i + ((ρ+h x:ℝ):WithBot ℝ))
    (ht : Top a h l i x ρ) : Top a' h' l i x ρ ∧
      (t:WithBot ℝ) < a' i + ((ρ+h' x:ℝ):WithBot ℝ) := by
  obtain ⟨i0,x0,ρ0,hc0,h0⟩ := hw
  obtain ⟨h1,h2,h3⟩ := ht
  have hv := h0.trans_le (h3 _ _ _ hc0)
  have e1 := n _ _ _ (h1.step hl)
  rw [max_eq_left hv.le] at e1
  have hv' : (t:WithBot ℝ) < a' i + ((ρ+h' x:ℝ):WithBot ℝ) := by
    by_contra hc
    rw [max_eq_right (not_lt.mp hc)] at e1
    exact hv.ne' e1
  rw [max_eq_left hv'.le] at e1
  refine ⟨⟨h1,fun e => ?_,fun i' x' ρ' hc => ?_⟩,hv'⟩
  · rw [e,WithBot.bot_add] at hv'
    exact not_lt_bot hv'
  · have e2 := n _ _ _ (hc.step hl)
    rw [← e1]
    exact (le_max_left _ _).trans (e2.symm.trans_le (max_le (h3 _ _ _ hc) hv.le))

lemma top_near (hl : l = 0 ∨ l = 1) (n : Near t a a' h h')
    (hw : ∃ i x ρ, Cross l i x ρ ∧ (t:WithBot ℝ) < a i + ((ρ+h x:ℝ):WithBot ℝ)) :
    Top a h l i x ρ ↔ Top a' h' l i x ρ := by
  refine ⟨fun k => (top_near_one hl n hw k).1,fun k => (top_near_one hl n.symm ?_ k).1⟩
  obtain ⟨i0,x0,ρ0,hc0,h0⟩ := hw
  refine ⟨i0,x0,ρ0,hc0,?_⟩
  have e := n _ _ _ (hc0.step hl)
  rw [max_eq_left h0.le] at e
  by_contra hc
  rw [max_eq_right (not_lt.mp hc)] at e
  exact h0.ne' e

/-! ### Winners of the inserted clocks -/

/-- The list of one class. -/
def lst (s : System) : Bool → Ordered.Offers
  | true => s.list
  | false => single s.list

lemma arrival_lst (s : System) (J : Bool) (i : ℤ) : s.arrival 0 J i =
    dA s.counts s.bits s.rest.toNNReal s.hor.toNNReal (lst s J) (i+s.cut.2) := by
  cases J
  · unfold System.arrival lst; rw [single_dA,add_zero]
  · unfold System.arrival lst; rw [add_zero]

lemma cross_shift {z : ℤ} : Cross (l+z) i x ρ ↔ Cross l (i-z) (x-z) ρ := by
  have e1 : (x = l+z) ↔ (x-z = l) := by omega
  unfold Cross
  rw [show (i-z = x-z) ↔ i = x by omega,show (i-z = l) ↔ i = l+z by omega,
    show (x-z = l-1 ∨ x-z = l+1) ↔ (x = l+z-1 ∨ x = l+z+1) by omega]
  simp only [e1]

section Clock

variable (hs : s.Admissible)
include hs

lemma clock_facts : 0 < s.rest.toNNReal ∧ s.rest.toNNReal ≤ s.hor.toNNReal ∧
    ∀ i, ¬ ring s.counts i s.rest.toNNReal :=
  ⟨Real.toNNReal_pos.mpr (rest_pos hs),
    Real.toNNReal_le_toNNReal (by unfold System.rest; linarith [hs.time.1]),
    fun i => hs.quiet i s.rest (by simp)⟩

lemma through_eq (J : Bool) (i x : ℤ) (ρ : ℝ) :
    through s.counts s.bits s.rest.toNNReal s.hor.toNNReal (lst s J) i x ρ =
      s.arrival 0 J (i-s.cut.2) + ((ρ+cont s (x-s.cut.2):ℝ):WithBot ℝ) := by
  have e := exit_cont hs (x-s.cut.2)
  rw [System.exit,sub_zero,sub_add_cancel] at e
  rw [through,e,arrival_lst,sub_add_cancel,add_assoc,WithBot.coe_add]

/-- The winning paths of the class J after the insertion at l. -/
def Wins (s : System) (l : ℤ) (J : Bool) (g : History) : Prop :=
  ∃ k, Whole (insN (l+s.cut.2) s.rest.toNNReal s.counts)
      (insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) s.hor.toNNReal g ∧
    (lst s J).site k = g.start ∧ (((lst s J).offer k + g.reward:ℝ):WithBot ℝ) =
      mABot (insN (l+s.cut.2) s.rest.toNNReal s.counts)
        (insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) s.hor.toNNReal (lst s J)

abbrev near (s : System) (g : History) : ℤ := g.site (before (-(s.rest.toNNReal:ℝ))) - s.cut.2
abbrev far (s : System) (g : History) : ℤ := g.site (Shells.after (-(s.rest.toNNReal:ℝ))) - s.cut.2

lemma wins_top (hg : Wins s l J g) :
    ∃ ρ, Top (s.arrival 0 J) (cont s) l (near s g) (far s g) ρ := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  obtain ⟨k,k1,k2,k3⟩ := hg
  obtain ⟨ρ,hc,hle⟩ := insert_le hs.good h1 h2 h3 k1 k2
  rw [through_eq hs] at hle
  refine ⟨ρ,cross_shift.mp hc,fun e => ?_,fun i' x' ρ' hc' => ?_⟩
  · rw [e,WithBot.bot_add] at hle
    exact WithBot.coe_ne_bot (le_bot_iff.mp hle)
  · by_cases hb : s.arrival 0 J i' = ⊥
    · rw [hb,WithBot.bot_add]; exact bot_le
    · rw [arrival_lst] at hb
      have hc2 : Cross (l+s.cut.2) (i'+s.cut.2) (x'+s.cut.2) ρ' :=
        cross_shift.mpr (by simpa using hc')
      obtain ⟨k',g',j1,j2,j3,-⟩ := insert_build hs.good h1 h2 h3 hc2 hb
      have := le_mABot (insert_good hs.good h1 h3) j1 j2
      rw [j3,← k3,through_eq hs,add_sub_cancel_right,add_sub_cancel_right] at this
      exact this.trans hle

lemma wins_exist (l : ℤ) (J : Bool) : ∃ g, Wins s l J g := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  obtain ⟨k,g,j1,j2,j3⟩ := mABot_attained (insert_good (l := l+s.cut.2) hs.good h1 h3)
    (mABot_ne (b := insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) (hor := s.hor.toNNReal)
      (l := lst s J) (insert_good hs.good h1 h3))
  exact ⟨g,k,j1,j2,j3.symm⟩

lemma top_wins (h : Top (s.arrival 0 J) (cont s) l i x ρ) :
    ∃ g, Wins s l J g ∧ near s g = i ∧ far s g = x := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  obtain ⟨hc,hb,hm⟩ := h
  rw [arrival_lst] at hb
  have hc2 : Cross (l+s.cut.2) (i+s.cut.2) (x+s.cut.2) ρ := cross_shift.mpr (by simpa using hc)
  obtain ⟨k,g,j1,j2,j3,j4,j5⟩ := insert_build hs.good h1 h2 h3 hc2 hb
  refine ⟨g,⟨k,j1,j2,le_antisymm (le_mABot (insert_good hs.good h1 h3) j1 j2) ?_⟩,
    by rw [near,j4]; ring,by rw [far,j5]; ring⟩
  obtain ⟨g',k',w1,w2,w3⟩ := wins_exist hs l J
  obtain ⟨ρ',hc',hle⟩ := insert_le hs.good h1 h2 h3 w1 w2
  rw [through_eq hs] at hle
  rw [← w3,j3,through_eq hs,add_sub_cancel_right,add_sub_cancel_right]
  exact hle.trans (hm _ _ _ (cross_shift.mp hc'))

lemma front_finite (l : ℤ) (J : Bool) : (front (s.arrival 0 J) (cont s) l).Finite :=
  (arrival_finite hs J).subset fun _ ⟨_,_,h⟩ => h.2.1

lemma back_finite (l : ℤ) (J : Bool) : (back (s.arrival 0 J) (cont s) l).Finite :=
  ((arrival_finite hs J).biUnion fun i _ => finite_Icc (i-1) (i+1)).subset
    fun _ ⟨_,_,h⟩ => mem_biUnion h.2.1 ⟨h.1.near.1,h.1.near.2⟩

lemma front_nonempty (l : ℤ) (J : Bool) : (front (s.arrival 0 J) (cont s) l).Nonempty := by
  obtain ⟨g,hg⟩ := wins_exist hs l J
  obtain ⟨ρ,h⟩ := wins_top hs hg
  exact ⟨_,_,_,h⟩

lemma back_nonempty (l : ℤ) (J : Bool) : (back (s.arrival 0 J) (cont s) l).Nonempty := by
  obtain ⟨g,hg⟩ := wins_exist hs l J
  obtain ⟨ρ,h⟩ := wins_top hs hg
  exact ⟨_,_,_,h⟩

lemma win_mem {v : Time} (hv : v ≤ s.hor.toNNReal) :
    w ∈ winSitesA (insN (l+s.cut.2) s.rest.toNNReal s.counts)
      (insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) s.hor.toNNReal (lst s J) v ↔
      ∃ g, Wins s l J g ∧ g.site (before (-(v:ℝ))) = w := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  have hn := insert_good (l := l+s.cut.2) hs.good h1 h3
  rw [win_iff hn hv (mABot_ne hn)]
  constructor
  · rintro ⟨k,g,j1,j2,j3,j4⟩
    exact ⟨g,⟨k,j1,j2,j3⟩,j4⟩
  · rintro ⟨g,⟨k,j1,j2,j3⟩,j4⟩
    exact ⟨k,g,j1,j2,j3,j4⟩

/-- Just before the inserted launch the winning sites are the best starts. -/
lemma win_front : w ∈ winSitesA (insN (l+s.cut.2) s.rest.toNNReal s.counts)
      (insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) s.hor.toNNReal (lst s J)
        s.rest.toNNReal ↔ w - s.cut.2 ∈ front (s.arrival 0 J) (cont s) l := by
  rw [win_mem hs (clock_facts hs).2.1]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨ρ,h⟩ := wins_top hs hg
    exact ⟨_,_,h⟩
  · rintro ⟨x,ρ,h⟩
    obtain ⟨g,hg,h1,-⟩ := top_wins hs h
    exact ⟨g,hg,by unfold near at h1; omega⟩

end Clock

/-- A path takes no step while its first site is quiet. -/
lemma quiet_steps {a c : Layer} (hp : p.Across X none a c)
    (hq : ∀ t e, a ≤ before t → Shells.after t ≤ c → ¬ Launch X t (p.start,e)) : p.steps = [] := by
  obtain ⟨hv,h1,h2⟩ := hp
  cases hs : p.steps with
  | nil => rfl
  | cons d L =>
    exfalso
    obtain ⟨-,k2,y,hy,hr⟩ := hv.2.2.2.2.1 d (by simp [hs])
    obtain ⟨t,e,h3,rfl,h5,-⟩ := required_plain.mp hr
    have hst : p.site (before t) = p.start := by
      have : ¬ d.post ≤ before t := by rw [h5]; exact instant_layer.not_ge
      simp [History.site,History.word,hs,this,Cell.tracedSites]
    rw [hst] at h3
    exact hq t e (h1 ▸ hy) (h5 ▸ h2 ▸ k2) h3

/-- Just after the inserted launch the winning sites are the best ends. -/
lemma win_back (hs : s.Admissible) (l : ℤ) (J : Bool) : ∃ r0 : Time, r0 < s.rest.toNNReal ∧
    ∀ v : Time, r0 < v → v < s.rest.toNNReal → ∀ w,
      (w ∈ winSitesA (insN (l+s.cut.2) s.rest.toNNReal s.counts)
        (insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) s.hor.toNNReal (lst s J) v ↔
        w - s.cut.2 ∈ back (s.arrival 0 J) (cont s) l) := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  set r := s.rest.toNNReal
  have hR : (insert 0 (⋃ x ∈ back (s.arrival 0 J) (cont s) l,
      {v : Time | v ≤ r ∧ ring s.counts (x+s.cut.2) v})).Finite :=
    ((back_finite hs l J).biUnion fun x _ => (hs.good.1 (x+s.cut.2)).2.2.2.1 r).insert 0
  obtain ⟨r0,hr0,hmax⟩ := exists_max_image _ id hR ⟨0,mem_insert _ _⟩
  refine ⟨r0,?_,fun v hv hv' w => ?_⟩
  · rcases hr0 with rfl | hr0
    · exact h1
    · obtain ⟨x,-,hx⟩ := mem_iUnion₂.mp hr0
      exact lt_of_le_of_ne hx.1 fun e => h3 _ (e ▸ hx.2)
  have hn := insert_good (l := l+s.cut.2) hs.good h1 h3
  have key (g : History) (hg : Wins s l J g) : g.site (before (-(v:ℝ))) - s.cut.2 = far s g := by
    obtain ⟨ρ,ht⟩ := wins_top hs hg
    obtain ⟨k,k1,-,-⟩ := hg
    have l1 : before (-(s.hor.toNNReal:ℝ)) ≤ Shells.after (-(r:ℝ)) :=
      (before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr h2))).trans instant_layer.le
    have l2 : Shells.after (-(r:ℝ)) ≤ before (-(v:ℝ)) :=
      after_before.mpr (neg_lt_neg (NNReal.coe_lt_coe.mpr hv'))
    have l3 : before (-(v:ℝ)) ≤ before 0 := before_iff.mpr (neg_nonpos.mpr v.coe_nonneg)
    obtain ⟨c1,c2⟩ := (CuttingPlanarity.cutting _).1 g none k1.1 _ _ (.inr (.inl rfl)) (.inl rfl)
      ⟨k1.2.1 ▸ l1,l2,k1.2.2 ▸ l3⟩
    have hst : (g.restrict (Shells.after (-(r:ℝ))) (before (-(v:ℝ)))).steps = [] := by
      refine quiet_steps c1 fun t e y1 y2 y3 => ?_
      have z1 : -(r:ℝ) < t := by
        rcases lt_or_ge (-(r:ℝ)) t with z | z
        · exact z
        · exact absurd (y1.trans (before_iff.mpr z)) instant_layer.not_ge
      have z2 : t < -(v:ℝ) := after_before.mp y2
      have z0 : t ≤ 0 := z2.le.trans (neg_nonpos.mpr v.coe_nonneg)
      have y4 := (insert_off hs.good h1 h3 z0 z1.ne').mp y3
      obtain ⟨u,rfl⟩ : ∃ u : Time, t = -(u:ℝ) :=
        ⟨(-t).toNNReal,by rw [Real.coe_toNNReal _ (neg_nonneg.mpr z0)]; ring⟩
      have y5 := ((PassageAgreement.launch_iff hs.good.1 e).mp y4).1
      have hu1 : v < u := NNReal.coe_lt_coe.mp (neg_lt_neg_iff.mp z2)
      have hu2 : u < r := NNReal.coe_lt_coe.mp (neg_lt_neg_iff.mp z1)
      have hm : u ∈ (insert 0 (⋃ x ∈ back (s.arrival 0 J) (cont s) l,
          {v : Time | v ≤ r ∧ ring s.counts (x+s.cut.2) v}) : Set Time) := by
        refine .inr (mem_iUnion₂.mpr ⟨far s g,⟨_,_,ht⟩,hu2.le,?_⟩)
        have : far s g + s.cut.2 = g.site (Shells.after (-(r:ℝ))) := by unfold far; ring
        rw [this]
        exact y5
      exact (hv.trans hu1).not_ge (hmax u hm)
    have := c2 (before (-(v:ℝ))) ⟨l2,le_rfl⟩
    have e2 := (empty_history hst).1
    rw [← this]
    exact congrArg (· - s.cut.2) e2
  rw [win_mem hs (hv'.le.trans h2)]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨ρ,h⟩ := wins_top hs hg
    rw [key g hg]
    exact ⟨_,_,h⟩
  · rintro ⟨i,ρ,h⟩
    obtain ⟨g,hg,-,h5⟩ := top_wins hs h
    exact ⟨g,hg,by have := key g hg; omega⟩

/-! ### The inserted test in relative sites -/

lemma sup_iff {W S : Set ℤ} {z : ℤ} (hW : ∀ w, w ∈ W ↔ w - z ∈ S) (hf : S.Finite)
    (hn : S.Nonempty) : sSup W = m + z ↔ IsGreatest S m := by
  have hne : W.Nonempty := by
    obtain ⟨y,hy⟩ := hn
    exact ⟨y+z,(hW _).mpr (by simpa using hy)⟩
  have hb : BddAbove W := by
    obtain ⟨B,hB⟩ := hf.bddAbove
    exact ⟨B+z,fun w hw => by have := hB ((hW w).mp hw); omega⟩
  constructor
  · intro e
    refine ⟨?_,fun y hy => ?_⟩
    · have := (hW _).mp (Int.csSup_mem hne hb)
      rwa [e,add_sub_cancel_right] at this
    · have := le_csSup hb ((hW (y+z)).mpr (by simpa using hy))
      omega
  · rintro ⟨h1,h2⟩
    refine IsGreatest.csSup_eq ⟨(hW _).mpr (by simpa using h1),fun w hw => ?_⟩
    have := h2 ((hW w).mp hw)
    omega

/-- The inserted test read off the arrays at the cut. -/
def Meets (a j : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l : ℤ) : Prop :=
  IsGreatest (front a h l) 0 ∧ IsGreatest (front j h l) 1 ∧
    ∃ m, IsGreatest (back a h l) m ∧ IsGreatest (back j h l) m

lemma insert_test (hs : s.Admissible) (l : ℤ) :
    insEvent s.counts s.bits s.hor.toNNReal s.hor s.list s.cut (l+s.cut.2) ↔
      Meets (s.arrival 0 true) (s.arrival 0 false) (cont s) l := by
  have hr := rest_pos hs
  have fr (J : Bool) (m : ℤ) := sup_iff (m := m) (fun w => win_front (w := w) (l := l) (J := J) hs)
    (front_finite hs l J) (front_nonempty hs l J)
  obtain ⟨r1,h1,k1⟩ := win_back hs l true
  obtain ⟨r2,h2,k2⟩ := win_back hs l false
  have q1 := fr true 0
  have q2 := fr false 1
  rw [zero_add] at q1
  rw [add_comm 1] at q2
  have pj (v : Time) : posJ (insN (l+s.cut.2) s.rest.toNNReal s.counts)
      (insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) s.hor.toNNReal s.list v =
      posA (insN (l+s.cut.2) s.rest.toNNReal s.counts)
        (insB (l+s.cut.2) s.rest.toNNReal s.counts s.bits) s.hor.toNNReal (single s.list) v :=
    single_posA.symm
  change (posA _ _ _ _ s.rest.toNNReal = _ ∧ posJ _ _ _ _ s.rest.toNNReal = _ ∧
    ∃ e : ℚ, (0:ℝ) < e ∧ ∀ q : ℚ, s.rest - (e:ℝ) < q → 0 < (q:ℝ) → (q:ℝ) < s.rest → _ = _) ↔ _
  unfold Meets
  refine and_congr q1 (and_congr ((pj _).congr_left.trans q2) ?_)
  set r := s.rest.toNNReal
  have hrr : (r:ℝ) = s.rest := Real.coe_toNNReal _ hr.le
  have back_at (v : Time) (hv : max r1 r2 < v) (hv' : v < r) :
      posA (insN (l+s.cut.2) r s.counts) (insB (l+s.cut.2) r s.counts s.bits) s.hor.toNNReal
        s.list v = posJ (insN (l+s.cut.2) r s.counts) (insB (l+s.cut.2) r s.counts s.bits)
          s.hor.toNNReal s.list v ↔
      ∃ m, IsGreatest (back (s.arrival 0 true) (cont s) l) m ∧
        IsGreatest (back (s.arrival 0 false) (cont s) l) m := by
    have b1 (m : ℤ) := sup_iff (m := m) (k1 v ((le_max_left _ _).trans_lt hv) hv')
      (back_finite hs l true) (back_nonempty hs l true)
    have b2 (m : ℤ) := sup_iff (m := m) (k2 v ((le_max_right _ _).trans_lt hv) hv')
      (back_finite hs l false) (back_nonempty hs l false)
    rw [pj]
    constructor
    · intro e
      refine ⟨posA (insN (l+s.cut.2) r s.counts) (insB (l+s.cut.2) r s.counts s.bits)
        s.hor.toNNReal s.list v - s.cut.2,(b1 _).mp (sub_add_cancel _ _).symm,
        (b2 _).mp (e.symm.trans (sub_add_cancel _ _).symm)⟩
    · rintro ⟨m,m1,m2⟩
      exact ((b1 m).mpr m1).trans ((b2 m).mpr m2).symm
  have hm : ((max r1 r2 : Time):ℝ) < s.rest := by
    rw [← hrr]; exact NNReal.coe_lt_coe.mpr (max_lt h1 h2)
  have conv {q : ℚ} (h0 : ((max r1 r2 : Time):ℝ) < q) (h3 : (q:ℝ) < s.rest) :
      max r1 r2 < (q:ℝ).toNNReal ∧ (q:ℝ).toNNReal < r :=
    ⟨Real.lt_toNNReal_iff_coe_lt.mpr h0,(Real.toNNReal_lt_toNNReal_iff hr).mpr h3⟩
  constructor
  · rintro ⟨e,he,hq⟩
    obtain ⟨q,g1,g2⟩ := exists_rat_btwn (max_lt hm (show s.rest - (e:ℝ) < s.rest by linarith))
    have g3 := (le_max_left _ _).trans_lt g1
    obtain ⟨c1,c2⟩ := conv g3 g2
    exact (back_at _ c1 c2).mp (hq q ((le_max_right _ _).trans_lt g1)
      ((NNReal.coe_nonneg _).trans_lt g3) g2)
  · intro hh
    obtain ⟨e,g1,g2⟩ := exists_rat_btwn (sub_pos.mpr hm)
    refine ⟨e,g1,fun q q1 _ q3 => ?_⟩
    obtain ⟨c1,c2⟩ := conv (q := q) (by linarith) q3
    exact (back_at _ c1 c2).mpr hh

/-! ### Both systems -/

/-- An ordinary winner gives a step at the cut of nonnegative normalized score. -/
lemma level_high (hs : s.Admissible) (l : ℤ) (J : Bool) (ht : t < 0) :
    ∃ i x ρ, Cross l i x ρ ∧ (t:WithBot ℝ) < level s 0 J i + ((ρ+cont s x:ℝ):WithBot ℝ) := by
  have hr := rest_pos hs
  obtain ⟨p,c,hp,he⟩ := idle_attained hs J
  obtain ⟨h1,h2⟩ := runs_iff.mp hp
  obtain ⟨h3,h4,h5⟩ := split_at (idle_iff.mp h1) (.inl rfl)
    (before_iff.mpr (show -s.cut.1 ≤ 0 by linarith [hs.time.1])) (before_iff.mpr hr.le)
  set i := p.site (before 0)
  have k1 := le_arrival (u := 0) hs le_rfl hs.time.1.le h2 (by rw [neg_zero]; exact h3)
  have k2 := le_exit hs (by linarith [hs.time.1]) hr.le h4
  rw [exit_cont hs,WithBot.coe_le_coe] at k2
  refine ⟨i,i,if i = l then 1 else 0,.inl ⟨rfl,rfl⟩,?_⟩
  have h0 : (0:ℝ) ≤ if i = l then 1 else 0 := by split_ifs <;> norm_num
  cases k : s.arrival 0 J i with
  | bot => rw [k] at k1; exact absurd (le_bot_iff.mp k1) WithBot.coe_ne_bot
  | coe v =>
    rw [k,WithBot.coe_le_coe] at k1
    rw [level,k,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_lt_coe]
    have : (p.reward:ℝ) = (p.restrict (before (-s.cut.1)) (before 0)).reward +
        (p.restrict (before 0) (before s.rest)).reward := by exact_mod_cast h5
    linarith

/-- The inserted tests agree. -/
lemma Match.meets (h : Match s s' V L A H) (hl : l = 0 ∨ l = 1) :
    Meets (s'.arrival 0 true) (s'.arrival 0 false) (cont s') l ↔
      Meets (s.arrival 0 true) (s.arrival 0 false) (cont s) l := by
  have hL := h.pos
  have key (J : Bool) (i x : ℤ) (ρ : ℝ) : Top (s.arrival 0 J) (cont s) l i x ρ ↔
      Top (s'.arrival 0 J) (cont s') l i x ρ := by
    have := top_near (i := i) (x := x) (ρ := ρ) hl (level_near (t := -(3*L)) (β := 0) h (by linarith) J)
      (level_high h.good l J (by linarith))
    exact (top_const _).symm.trans (this.trans (top_const _))
  unfold Meets front back
  simp only [key]

/-- The second conclusion of L:tt-windows. -/
theorem Match.meeting (h : Match s s' V L A H) : s'.meeting = s.meeting := by
  have key (l : ℤ) (hl : l = 0 ∨ l = 1) :
      insEvent s'.counts s'.bits s'.hor.toNNReal s'.hor s'.list s'.cut (l+s'.cut.2) ↔
        insEvent s.counts s.bits s.hor.toNNReal s.hor s.list s.cut (l+s.cut.2) := by
    rw [insert_test h.good,insert_test h.good',h.meets hl]
  have k0 := key 0 (.inl rfl)
  have k1 := key 1 (.inr rfl)
  rw [zero_add,zero_add] at k0
  rw [add_comm 1,add_comm 1] at k1
  unfold System.meeting meetCount
  simp only [k0,k1]

end TetrominoDeposition.Exchange.Windows
