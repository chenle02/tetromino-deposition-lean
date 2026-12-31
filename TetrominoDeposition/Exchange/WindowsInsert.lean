/-
Le Chen. Paths of the clocks with one launch inserted at the cut. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.WindowsCapped
public import TetrominoDeposition.Exchange.WinnersMeet
public import TetrominoDeposition.Exchange.PriceTable.InsertGood

@[expose] public section
noncomputable section

open Function Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Windows

open Shells PriceSample
open Graphical (Counts good Time ring)

variable {n : Counts} {b : Cell.Bits} {r q hor : Time} {L : Ordered.Offers}
  {X Y : Cell.AxisZ} {T t u ρ : ℝ} {l i x : ℤ} {p g : History} {e : Bool}

/-- One step at the inserted launch, from i to x with reward ρ. -/
def Cross (l i x : ℤ) (ρ : ℝ) : Prop :=
  (i = x ∧ ρ = if x = l then 1 else 0) ∨ (i = l ∧ (x = l-1 ∨ x = l+1) ∧ ρ = 0)

lemma Cross.step (hl : l = 0 ∨ l = 1) (h : Cross l i x ρ) : Step i x ρ :=
  ⟨x,.inl rfl,.inr ⟨l,hl,h⟩⟩

lemma Cross.near (h : Cross l i x ρ) : i-1 ≤ x ∧ x ≤ i+1 := by
  rcases h with ⟨h,-⟩ | ⟨h,h',-⟩ <;> omega

/-! ### One instant -/

lemma instant_layer : before T < Shells.after T :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,by change (0:Fin 3) < 2; decide⟩)

lemma instant_eq (h1 : before T ≤ before t) (h2 : Shells.after t ≤ Shells.after T) : t = T := by
  have a1 := before_iff.mp h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact absurd h a1.not_gt
  · exact h.1

lemma required_plain {a c : Layer} {z : Option Cell.Tag} : Required X none i a c z ↔
    ∃ t e, Launch X t (i,e) ∧ a = before t ∧ c = Shells.after t ∧ z = some (i,e) := by
  simp [Required]

/-- With the one launch (l,E) at time T, a path steps from one side to the other as in Cross. -/
lemma instant_cross (hX : ∀ i e, Launch X T (i,e) ↔ i = l ∧ e = true)
    (hp : p.Across X none (before T) (Shells.after T)) : Cross l p.start p.finish p.reward := by
  obtain ⟨hv,h1,h2⟩ := hp
  have s0 : p.site (before T) = p.start := h1 ▸ CuttingPlanarity.site_initial hv
  have hd (d : Decision) (h : d ∈ p.steps) : d.post = Shells.after T ∧ d.tag = some (l,true) ∧
      p.start = l ∧ d.Allowed := by
    obtain ⟨k1,k2,a,ha,hr⟩ := hv.2.2.2.2.1 d h
    obtain ⟨t,e,h3,rfl,h5,h6⟩ := required_plain.mp hr
    rw [h1] at ha
    rw [h5,h2] at k2
    obtain rfl := instant_eq ha k2
    rw [s0] at h3 h6
    obtain ⟨h7,rfl⟩ := (hX _ _).mp h3
    exact ⟨h5,by rw [h6,h7],h7,k1⟩
  cases hs : p.steps with
  | nil =>
    obtain ⟨e1,e2⟩ := empty_history hs
    have hne : p.start ≠ l := by
      intro e
      obtain ⟨d,hd,-⟩ := hv.2.2.2.2.2 (before T) (Shells.after T) _ h1.le h2.ge
        (required_plain.mpr ⟨T,true,(hX _ _).mpr ⟨s0.trans e,rfl⟩,rfl,rfl,rfl⟩)
      rw [hs] at hd
      exact absurd hd List.not_mem_nil
    exact .inl ⟨e1.symm,by rw [e1,e2,ite_eq_right hne]; simp⟩
  | cons d L =>
    obtain ⟨d1,d2,d3,d4⟩ := hd d (by simp [hs])
    have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons c L =>
        have hw := hv.2.2.2.1
        rw [hs] at hw
        have := (List.pairwise_cons.mp hw).1 c List.mem_cons_self
        rw [d1,(hd c (by simp [hs])).1] at this
        exact absurd this (lt_irrefl _)
    subst hL
    have hf : p.finish = p.start + d.move := by
      simp [History.finish,History.site,History.word,hs,h2,d1,Cell.tracedSites]
    have hw : p.reward = if d.move = 0 then 1 else 0 := by
      rw [Decision.Allowed,d2] at d4
      simp only [History.reward,hs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,Decision.reward,d2]
      exact (Cell.cell_data true).2.2 _ d4
    rw [Decision.Allowed,d2] at d4
    replace d4 : d.move ∈ Graphical.readers (Cell.cell true) := d4
    rw [(Cell.cell_data true).2.1] at d4
    simp only [ite_true,Finset.mem_insert,Finset.mem_singleton] at d4
    rcases d4 with k | k | k
    · exact .inr ⟨d3,.inl (by rw [hf,k,d3]; ring),by rw [hw,k]; simp⟩
    · exact .inl ⟨by rw [hf,k,add_zero],by rw [hw,hf,k,d3]; simp⟩
    · exact .inr ⟨d3,.inr (by rw [hf,k,d3]),by rw [hw,k]; simp⟩

/-- Each such step is a path. -/
lemma cross_instant (hX : ∀ i e, Launch X T (i,e) ↔ i = l ∧ e = true) (h : Cross l i x ρ) :
    ∃ p, Endpoints X none (before T) (Shells.after T) i x p ∧ (p.reward:ℝ) = ρ := by
  by_cases k : i = l
  · subst k
    have hm : x-i = -1 ∨ x-i = 0 ∨ x-i = 1 := by have := h.near; omega
    let p : History := ⟨before T,Shells.after T,i,[⟨Shells.after T,some (i,true),x-i⟩]⟩
    have s0 : p.site (before T) = i := by
      simp [p,History.site,History.word,Cell.tracedSites,instant_layer.not_ge]
    have ha : x-i ∈ Graphical.readers (Cell.cell true) := by
      rw [(Cell.cell_data true).2.1]
      rcases hm with k | k | k <;> rw [k] <;> simp
    refine ⟨p,⟨⟨⟨.inl rfl,.inr (.inl rfl),instant_layer.le,by simp [p],?_,?_⟩,rfl,rfl⟩,rfl,?_⟩,?_⟩
    · intro d hd
      obtain rfl := List.mem_singleton.mp hd
      exact ⟨ha,le_rfl,before T,le_rfl,required_plain.mpr
        ⟨T,true,(hX _ _).mpr ⟨s0,rfl⟩,rfl,rfl,by rw [s0]⟩⟩
    · intro a c z h1 h2 hr
      obtain ⟨t,e,h3,rfl,rfl,rfl⟩ := required_plain.mp hr
      obtain rfl := instant_eq h1 h2
      obtain ⟨h5,rfl⟩ := (hX _ _).mp h3
      exact ⟨_,List.mem_singleton_self _,rfl,by rw [h5]⟩
    · simp [p,History.finish,History.site,History.word,Cell.tracedSites]
    · have hw : p.reward = if x-i = 0 then 1 else 0 := by
        simp only [p,History.reward,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          add_zero,Decision.reward]
        exact (Cell.cell_data true).2.2 _ ha
      rw [hw]
      rcases h with ⟨h,h'⟩ | ⟨-,h,h'⟩
      · rw [h',h]; simp
      · have : ¬ (x-i = 0) := by omega
        rw [h',ite_eq_right this]; simp
  · obtain ⟨rfl,h'⟩ : i = x ∧ ρ = 0 := by
      rcases h with ⟨h,h'⟩ | ⟨h,-⟩
      · exact ⟨h,by rw [h',ite_eq_right (h ▸ k)]⟩
      · exact absurd h k
    refine ⟨⟨before T,Shells.after T,i,[]⟩,⟨⟨⟨.inl rfl,.inr (.inl rfl),instant_layer.le,.nil,
      by simp,?_⟩,rfl,rfl⟩,rfl,(empty_history rfl).1⟩,by rw [(empty_history rfl).2,h']; simp⟩
    intro a c z h1 h2 hr
    obtain ⟨t,e,h3,rfl,rfl,rfl⟩ := required_plain.mp hr
    obtain rfl := instant_eq h1 h2
    exact absurd ((hX _ _).mp h3).1 k

/-- Without a launch at time T, one side of T is as good as the other. -/
lemma instant_far (hX : ∀ i e, ¬ Launch X T (i,e)) {c : Layer} (hc : Shells.after T ≤ c)
    (hp : Endpoints X none (before T) c i x p) :
    ∃ q, Endpoints X none (Shells.after T) c i x q ∧ q.reward = p.reward := by
  obtain ⟨hv,rfl,rfl⟩ := hp
  obtain ⟨h1,h2,h3⟩ := split_at hv (.inr (.inl rfl)) instant_layer.le hc
  have hs : (p.restrict (before T) (Shells.after T)).steps = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨⟨-,-,-,-,h,-⟩,-,-⟩ := h1.1
    obtain ⟨-,k2,a,ha,hr⟩ := h d hd
    obtain ⟨t,e,h3,rfl,h5,-⟩ := required_plain.mp hr
    rw [h5] at k2
    obtain rfl := instant_eq ha k2
    exact hX _ _ h3
  obtain ⟨e1,e2⟩ := empty_history hs
  have e3 : p.site (Shells.after T) = p.start := by rw [← h1.2.2,e1,h1.2.1]
  exact ⟨_,⟨h2.1,h2.2.1.trans e3,h2.2.2⟩,by rw [h3,e2,zero_add]⟩

lemma instant_near (hX : ∀ i e, ¬ Launch X T (i,e)) {c : Layer}
    (hq : Endpoints X none (Shells.after T) c i x p) :
    ∃ q, Endpoints X none (before T) c i x q ∧ q.reward = p.reward := by
  have h0 : Endpoints X none (before T) (Shells.after T) i i ⟨before T,Shells.after T,i,[]⟩ := by
    refine ⟨⟨⟨.inl rfl,.inr (.inl rfl),instant_layer.le,.nil,by simp,?_⟩,rfl,rfl⟩,rfl,
      (empty_history rfl).1⟩
    intro a c z h1 h2 hr
    obtain ⟨t,e,h3,rfl,rfl,rfl⟩ := required_plain.mp hr
    obtain rfl := instant_eq h1 h2
    exact absurd h3 (hX _ _)
  obtain ⟨h1,h2,-⟩ := join_at h0 hq
  exact ⟨_,h1,by rw [h2,(empty_history rfl).2,zero_add]⟩

/-- A path reads its axis between its two ends. -/
lemma change_axis {a c : Layer} (h : ∀ t i e, a ≤ before t → Shells.after t ≤ c →
      (Launch X t (i,e) ↔ Launch Y t (i,e)))
    (hp : Endpoints X none a c i x p) : Endpoints Y none a c i x p := by
  obtain ⟨⟨hv,rfl,rfl⟩,h2⟩ := hp
  refine ⟨⟨transfer hv hv.1 hv.2.1 fun a c z ha hc => ?_,rfl,rfl⟩,h2⟩
  rw [required_plain,required_plain]
  constructor
  · rintro ⟨t,e,h3,rfl,rfl,h4⟩
    exact ⟨t,e,(h _ _ _ ha hc).mp h3,rfl,rfl,h4⟩
  · rintro ⟨t,e,h3,rfl,rfl,h4⟩
    exact ⟨t,e,(h _ _ _ ha hc).mpr h3,rfl,rfl,h4⟩

/-! ### The inserted clocks -/

abbrev insN (l : ℤ) (r : Time) (n : Counts) : Counts := Ages.Insert.addRing l r n
abbrev insB (l : ℤ) (r : Time) (n : Counts) (b : Cell.Bits) : Cell.Bits :=
  Ages.Insert.addBit l (n l r) true b

lemma insert_good (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ ring n a r) : good (insN l r n) :=
  PriceTable.InsertChain.good_addRing hn hr hq

lemma insert_at (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ ring n a r) (i : ℤ) (e : Bool) :
    Launch (pastAxis (insN l r n) (insB l r n b)) (-(r:ℝ)) (i,e) ↔ i = l ∧ e = true := by
  refine (PassageAgreement.launch_iff (insert_good hn hr hq).1 e).trans ?_
  rw [Ages.Insert.ring_add hn.1 hr hq]
  constructor
  · rintro ⟨h | ⟨rfl,-⟩,h2⟩
    · exact absurd h (hq _)
    · refine ⟨rfl,?_⟩
      rw [← h2]
      exact Ages.Insert.bit_at hn.1 hr hq true b
  · rintro ⟨rfl,rfl⟩
    exact ⟨.inr ⟨rfl,rfl⟩,Ages.Insert.bit_at hn.1 hr hq true b⟩

lemma insert_off (hn : good n) (hr : 0 < r) (hq : ∀ a, ¬ ring n a r) (ht : t ≤ 0)
    (hne : t ≠ -(r:ℝ)) : Launch (pastAxis (insN l r n) (insB l r n b)) t (i,e) ↔
      Launch (pastAxis n b) t (i,e) := by
  obtain ⟨v,rfl⟩ : ∃ v : Time, t = -(v:ℝ) := 
    ⟨(-t).toNNReal,by rw [Real.coe_toNNReal _ (neg_nonneg.mpr ht)]; ring⟩
  have hv : v ≠ r := fun h => hne (by rw [h])
  refine (PassageAgreement.launch_iff (insert_good hn hr hq).1 e).trans
    (Iff.trans ?_ (PassageAgreement.launch_iff hn.1 e).symm)
  rw [Ages.Insert.ring_add hn.1 hr hq]
  constructor
  · rintro ⟨h | ⟨-,h⟩,h2⟩
    · exact ⟨h,by rw [← h2]; exact (Ages.Insert.bit_ring hn.1 hq true b h).symm⟩
    · exact absurd h hv
  · rintro ⟨h,h2⟩
    exact ⟨.inl h,by rw [← h2]; exact Ages.Insert.bit_ring hn.1 hq true b h⟩

lemma quiet_past (hn : good n) (hq : ∀ a, ¬ ring n a r) (i : ℤ) (e : Bool) :
    ¬ Launch (pastAxis n b) (-(r:ℝ)) (i,e) := fun h =>
  hq i ((PassageAgreement.launch_iff hn.1 e).mp h).1

/-- The score of a step at the cut, with the best arrival and the best continuation. -/
def through (n : Counts) (b : Cell.Bits) (r hor : Time) (L : Ordered.Offers)
    (i x : ℤ) (ρ : ℝ) : WithBot ℝ :=
  dA n b r hor L i + ((ρ:ℝ):WithBot ℝ) + hMax n b r x

lemma dA_attained (hn : good n) (h : r ≤ hor) (hb : dA n b r hor L i ≠ ⊥) :
    ∃ k p, Endpoints (pastAxis n b) none (before (-(hor:ℝ))) (before (-(r:ℝ))) (L.site k) i p ∧
      dA n b r hor L i = ((L.offer k + p.reward:ℝ):WithBot ℝ) := by
  have : Nonempty (Fin L.size) := ⟨⟨0,L.nonempty⟩⟩
  obtain ⟨k,-,hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k : Fin L.size => ((L.offer k:ℝ):WithBot ℝ) + pval n b r hor i (L.site k))
  change dA n b r hor L i = _ at hk
  obtain ⟨p,hp,he⟩ := pval_attained hn h
    (show pval n b r hor i (L.site k) ≠ ⊥ from fun e => hb (by rw [hk,e]; rfl))
  exact ⟨k,p,hp,by rw [hk,he]; rfl⟩

lemma zero_past : before (0:ℝ) = before (-((0:Time):ℝ)) := by simp

/-- A path of the inserted clocks scores at most its step, and steps as in Cross. -/
lemma insert_le (hn : good n) (hr : 0 < r) (hh : r ≤ hor) (hq : ∀ a, ¬ ring n a r)
    (hg : Whole (insN l r n) (insB l r n b) hor g) {k : Fin L.size} (hk : L.site k = g.start) :
    ∃ ρ, Cross l (g.site (before (-(r:ℝ)))) (g.site (Shells.after (-(r:ℝ)))) ρ ∧
      ((L.offer k + g.reward:ℝ):WithBot ℝ) ≤
        through n b r hor L (g.site (before (-(r:ℝ)))) (g.site (Shells.after (-(r:ℝ)))) ρ := by
  have hr' : -(r:ℝ) < 0 := neg_lt_zero.mpr (NNReal.coe_pos.mpr hr)
  obtain ⟨h1,h2,h3⟩ := split_at hg (.inl rfl)
    (before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hh))) (before_iff.mpr hr'.le)
  obtain ⟨h4,h5,h6⟩ := split_at h2.1 (.inr (.inl rfl)) instant_layer.le (after_before.mpr hr')
  have hc := instant_cross (insert_at hn hr hq) h4.1
  have e2 : (g.restrict (before (-(r:ℝ))) (before 0)).site (Shells.after (-(r:ℝ))) =
      g.site (Shells.after (-(r:ℝ))) :=
    ((CuttingPlanarity.cutting _).1 g none hg.1 _ _ (.inl rfl) (.inl rfl)
      ⟨hg.2.1 ▸ before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hh)),before_iff.mpr hr'.le,
        hg.2.2.ge⟩).2 _ ⟨instant_layer.le,after_before.mpr hr'⟩
  rw [h4.2.1,h4.2.2,h2.2.1,e2] at hc
  refine ⟨_,hc,?_⟩
  have m1 := change_axis (Y := pastAxis n b) (fun t i e _ h => insert_off hn hr hq
    ((after_before.mp h).le.trans hr'.le) (after_before.mp h).ne) h1
  have m3 := change_axis (Y := pastAxis n b) (fun t i e h h' => insert_off hn hr hq
    (after_before.mp h').le (fun e => by rw [e] at h; exact instant_layer.not_ge h)) h5
  obtain ⟨g3,m3,m4⟩ := instant_near (quiet_past hn hq) m3
  have v1 := le_dA (l := L) (k := k) hn hh (hk ▸ m1)
  rw [e2,zero_past] at m3
  have v3 := (reward_le_pval (s := 0) hn bot_le m3).trans (pval_le_sMax hn _ _)
  have hw : (L.offer k + g.reward:ℝ) = (L.offer k + (g.restrict (before (-(hor:ℝ)))
      (before (-(r:ℝ)))).reward) + (((g.restrict (before (-(r:ℝ))) (before 0)).restrict
        (before (-(r:ℝ))) (Shells.after (-(r:ℝ)))).reward:ℝ) + (g3.reward:ℝ) := by
    rw [h3,h6,m4]; push_cast; ring
  rw [hw,WithBot.coe_add,WithBot.coe_add]
  exact add_le_add (add_le_add v1 le_rfl) v3

/-- Each step at the cut is on a path of the inserted clocks with its score. -/
lemma insert_build (hn : good n) (hr : 0 < r) (hh : r ≤ hor) (hq : ∀ a, ¬ ring n a r)
    (hc : Cross l i x ρ) (hb : dA n b r hor L i ≠ ⊥) :
    ∃ k g, Whole (insN l r n) (insB l r n b) hor g ∧ L.site k = g.start ∧
      ((L.offer k + g.reward:ℝ):WithBot ℝ) = through n b r hor L i x ρ ∧
      g.site (before (-(r:ℝ))) = i ∧ g.site (Shells.after (-(r:ℝ))) = x := by
  have hr' : -(r:ℝ) < 0 := neg_lt_zero.mpr (NNReal.coe_pos.mpr hr)
  obtain ⟨k,g1,h1,v1⟩ := dA_attained hn hh hb
  obtain ⟨g2,h2,v2⟩ := cross_instant (insert_at (b := b) hn hr hq) hc
  obtain ⟨y,hy⟩ := sMax_attained (b := b) (hor := r) hn x
  have hx : hMax n b r x ≠ ⊥ := by
    have := mABot_ne (b := b) (hor := r) (l := single ⟨1,one_pos,fun _ => 0,fun _ => 0,x⟩) hn
    rwa [single_mABot] at this
  obtain ⟨g3,h3,v3⟩ := pval_attained (s := 0) hn bot_le
    (show pval n b 0 r y x ≠ ⊥ from fun e => hx (hy.trans e))
  rw [← zero_past] at h3
  obtain ⟨g4,h4,v4⟩ := instant_far (quiet_past hn hq) (after_before.mpr hr') h3
  have m1 := change_axis (Y := pastAxis (insN l r n) (insB l r n b)) (fun t i e _ h =>
    (insert_off hn hr hq ((after_before.mp h).le.trans hr'.le) (after_before.mp h).ne).symm) h1
  have m4 := change_axis (Y := pastAxis (insN l r n) (insB l r n b)) (fun t i e h h' =>
    (insert_off hn hr hq (after_before.mp h').le
      (fun e => by rw [e] at h; exact instant_layer.not_ge h)).symm) h4
  obtain ⟨j1,j2,j3⟩ := join_at h2 m4
  obtain ⟨j4,j5,j6⟩ := join_at m1 j1
  refine ⟨k,_,j4.1,j4.2.1.symm,?_,j6,?_⟩
  · have hz : hMax n b r x = ((g3.reward:ℝ):WithBot ℝ) := hy.trans v3
    rw [through,v1,hz,← WithBot.coe_add,← WithBot.coe_add,j5,j2,v4,← v2]
    congr 1; push_cast; ring
  · have hle : before (-(hor:ℝ)) ≤ before (-(r:ℝ)) :=
      before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hh))
    have k1 := ((CuttingPlanarity.cutting _).2.2 g1 (g2.join g4) none m1.1.1 j1.1.1
      (m1.1.2.2.trans j1.1.2.1.symm) (m1.2.2.trans j1.2.1.symm)).2.2.2
    rw [j1.1.2.1,j1.1.2.2] at k1
    have k2 := ((CuttingPlanarity.cutting _).1 _ none j4.1.1 (before (-(r:ℝ))) (before 0)
      (.inl rfl) (.inl rfl) ⟨j4.1.2.1 ▸ hle,before_iff.mpr hr'.le,j4.1.2.2.ge⟩).2
        (Shells.after (-(r:ℝ))) ⟨instant_layer.le,after_before.mpr hr'⟩
    rw [k1,j3] at k2
    exact k2.symm

end TetrominoDeposition.Exchange.Windows
