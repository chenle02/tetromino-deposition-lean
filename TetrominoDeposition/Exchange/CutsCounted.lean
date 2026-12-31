/-
Le Chen. Count moments. A counted pair of the price family lies in the measurable event,
and its site is bounded by the reach. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsRead
public import TetrominoDeposition.Exchange.CutsEarly
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count PriceSample Early Sizes
open Cell (AxisZ)
open Graphical (Counts Time chain_mono)

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {hor : Time} {l : Ordered.Offers}
  {X Y : AxisZ} {p q : History} {D t : ℝ} {i x y : ℤ}

/-- The two lists of the experiment. -/
def pick (l : Ordered.Offers) : Bool → Ordered.Offers
  | false => l
  | true => single l

def lists (l : Ordered.Offers) : Lists :=
  ⟨fun j => (pick l j).size,fun j => (pick l j).site,fun j => (pick l j).offer⟩

lemma layer_of_time {c : Layer} (h : IsLayer none c) : c = before (time c) ∨ c = after (time c) := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd rfl h.1

lemma before_after (t : ℝ) : before t ≤ after t := Prod.Lex.le_iff.mpr (.inr ⟨rfl,Fin.zero_le _⟩)

/-- Across a time without launches the site does not change. -/
lemma site_still (hp : p.Valid X none) (hq : ∀ k, ¬ Launch X t k) (h1 : p.first ≤ before t)
    (h2 : after t ≤ p.last) : p.site (after t) = p.site (before t) := by
  have h := (CuttingPlanarity.cutting X).1 p none hp (before t) (after t) (.inl rfl)
    (.inr (.inl rfl)) ⟨h1,before_after t,h2⟩
  have hs := (Diameter.splice_quiet hq h.1).1
  have he : (p.restrict (before t) (after t)).finish = p.site (after t) :=
    h.2 _ ⟨before_after t,le_rfl⟩
  rw [← he,hs]
  rfl

/-- Both sides of the cut have the same site. -/
lemma site_cut (hp : p.Valid X none) (hq : ∀ k, ¬ Launch X t k) (h1 : p.first ≤ before t)
    (h2 : after t ≤ p.last) {c : Layer} (hc : IsLayer none c) (ht : time c = t) :
    p.site c = p.site (before t) := by
  rcases layer_of_time hc with h | h <;> rw [h,ht]
  exact site_still hp hq h1 h2

lemma slab_layers : Diameter.slab (-(hor:ℝ)) hor X p ↔
    p.Across X none (before (-(hor:ℝ))) (after 0) := by
  rw [Diameter.slab,neg_add_cancel]

/-- One of the two paths, in the coordinates of the count. -/
lemma counted_path (hX : Rel (hor:ℝ) 0 (axis u n b) X) (hp : Whole n b hor p) {β ℓ : ℝ}
    (ht0 : 0 < t) (ht : t < hor) (hq : ∀ k, ¬ Launch (axis u n b) (-(hor-t)) k)
    (hx : |(p.site (before (-(hor-t))):ℝ)-x| ≤ ℓ)
    (hc : Contender (Diameter.slab (-(hor:ℝ)) hor (axis u n b)) (Free l.site l.offer) β
      (endAt (after 0) p)) :
    Contender (whole hor X) (Faces (top l.site l.offer) fun _ => ↑(0:ℝ)) β
        (carry hor 0 (endAt (after 0) p)) ∧
      Narrow 0 1 ℓ (t,(x:ℝ)) (carry hor 0 (endAt (after 0) p)) := by
  have hs := slab_layers.mp (slab_mem (u := u) hp)
  constructor
  · refine contender_top.mpr ?_
    have hc' : Contender (fun p => p.Across (axis u n b) none (before (-(hor:ℝ))) (after 0))
        (Free l.site l.offer) β (endAt (after 0) p) := by
      convert hc using 2
      exact slab_layers.symm
    have := carry_contender hX hc'
    rw [moveLayer_before,moveLayer_after,neg_add_cancel,zero_add] at this
    simp only [sub_zero] at this
    exact this
  · intro c hc hct
    obtain ⟨c',hc',rfl⟩ := carry_of_on hc
    have h1 : time c' = -(hor-t) := by
      have h2 : time c' + hor ∈ Icc (t-8*0) (t+8*0) := hct
      simp only [mul_zero,sub_zero,add_zero,Icc_self,mem_singleton_iff] at h2
      linarith
    rw [carry_site,site_cut hs.1 hq (by
      rw [hs.2.1]; exact before_mono (by linarith)) (by
      rw [hs.2.2]; exact Prod.Lex.le_iff.mpr (.inl (by change -(hor-t) < 0; linarith))) hc'.1 h1,sub_zero]
    change |_-(x:ℝ)| ≤ ℓ*1
    rw [mul_one]
    exact hx

/-- Restriction to the past of the cut keeps the sites. -/
lemma past_restrict (hp : Whole n b hor p) (ht0 : 0 < t) (ht : t < hor) :
    let a := before (-(hor:ℝ))
    let c := before (-(hor-t))
    (p.restrict a c).Across (pastAxis n b) none a c ∧
      ∀ e ∈ Icc a c, (p.restrict a c).site e = p.site e := by
  intro a c
  refine (CuttingPlanarity.cutting (pastAxis n b)).1 p none hp.1 a c (.inl rfl) (.inl rfl) ⟨?_,?_,?_⟩
  · exact hp.2.1.le
  · exact before_mono (by linarith)
  · rw [hp.2.2]
    exact before_mono (by linarith)

theorem counted_met (hn : Graphical.good n) (hX : Rel (hor:ℝ) 0 (axis u n b) X)
    (hq : ∀ r : ℚ, ∀ k, ¬ Launch (axis u n b) (-(hor-r)) k)
    (hc : countedAt n b hor hor l D i x) :
    Met hor (Real.log (2+hor)^D) (Real.log (2+hor)^D) i x (lists l) X := by
  obtain ⟨t,h1,h2,h3,h4,k,p,q,x',hp,hq',hk,hj,hx,hx',hd,hap,hA,hJ⟩ := hc
  change |(x:ℝ)-x'| ≤ Real.log (2+hor)^D at hd
  have hℓ : 0 ≤ Real.log (2+hor)^D := (abs_nonneg _).trans hd
  have cp := counted_path (x := x) (β := Real.log (2+hor)^D) hX hp h3 h4 (hq t) (ℓ := Real.log (2+hor)^D)
    (by rw [hx,sub_self,abs_zero]; exact hℓ) (contender_past (u := u) hn hp hk hA)
  have cq := counted_path (x := x) (β := Real.log (2+hor)^D) (l := single l) hX hq' h3 h4 (hq t) (ℓ := Real.log (2+hor)^D)
    (by rw [hx',abs_sub_comm]; exact hd)
    (contender_past (u := u) (l := single l) (k := (0 : Fin 1)) hn hq' hj.symm
      (by rw [single_mAVal]; change _ - (0+(q.reward:ℝ)) ≤ _; rw [zero_add]; exact hJ))
  refine ⟨t,⟨⟨h1,h2⟩,h4.le⟩,fun j => carry hor 0 (endAt (after 0) (bif j then q else p)),
    fun c hct hm => ?_,?_⟩
  · obtain ⟨m1,m2,m3⟩ := hm
    obtain ⟨c',o1,rfl⟩ := carry_of_on m1
    obtain ⟨c'',o2,he⟩ := carry_of_on m2
    obtain rfl := moveLayer_inj.mp he
    rw [carry_site,carry_site,sub_zero,sub_zero] at m3
    have hct' : time c'' ≤ -(hor-t) := by
      have : time c'' + hor ≤ t := hct
      linarith
    have sp := slab_layers.mp (slab_mem (u := u) hp)
    have sq := slab_layers.mp (slab_mem (u := u) hq')
    have rp := past_restrict hp h3 h4
    have rq := past_restrict hq' h3 h4
    have key (e : Layer) (le : IsLayer none e) (he : e ∈ Icc (before (-(hor:ℝ))) (before (-(hor-t))))
        (hs : p.site e = q.site e) : False := by
      refine hap e ⟨⟨le,?_⟩,⟨le,?_⟩,?_⟩
      · exact he
      · exact he
      · rw [rp.2 e he,rq.2 e he]
        exact hs
    have ho : before (-(hor:ℝ)) ≤ c'' := o1.2.1.trans' hp.2.1.symm.le
    rcases le_or_gt c'' (before (-(hor-t))) with h | h
    · exact key c'' o1.1 ⟨ho,h⟩ m3
    · have h5 : time c'' = -(hor-t) := le_antisymm hct' (Interior.time_mono h.le)
      have w1 : before (-(hor:ℝ)) ≤ before (-(hor-t)) := before_mono (by linarith)
      have w2 : after (-(hor-t)) ≤ after 0 :=
        Prod.Lex.le_iff.mpr (.inl (by change -((hor:ℝ)-t) < 0; linarith))
      have e1 := site_cut sp.1 (hq t) (sp.2.1 ▸ w1) (sp.2.2 ▸ w2) o1.1 h5
      have e2 := site_cut sq.1 (hq t) (sq.2.1 ▸ w1) (sq.2.2 ▸ w2) o1.1 h5
      exact key _ (.inl rfl) ⟨w1,le_rfl⟩ (e1.symm.trans (m3.trans e2))
  · rintro (_ | _)
    exacts [cp,cq]

/-! ### The reach -/

lemma reach_bdd (hn : Graphical.good n) : BddAbove {r : ℝ | ∃ (q : ℚ) (x st : ℤ), 0 ≤ (q : ℝ) ∧
    (q : ℝ) ≤ hor ∧ (st = l.j ∨ ∃ k : Fin l.size, l.site k = st) ∧
    Cell.passage n (Cell.marks b) (Real.toNNReal (hor - (q : ℝ))) hor x st ≠ ⊥ ∧ r = |(x : ℝ)|} := by
  classical
  choose k hk using fun x => hn.2 0 hor bot_le x
  let s : Finset ℤ := insert l.j (Finset.univ.image l.site)
  refine ⟨∑ z ∈ s, (|(z:ℝ)|+4*(k z:ℝ)),?_⟩
  rintro _ ⟨q,x,st,-,-,hst,hp,rfl⟩
  have hs : st ∈ s := by
    rcases hst with rfl | ⟨m,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  have hw : (Cell.weightsAt n (Cell.marks b) (Real.toNNReal (hor - (q : ℝ))) hor x st).Nonempty := by
    by_contra h
    exact hp (by simp [Cell.passage,h])
  obtain ⟨v,cs,hr⟩ := hw
  obtain ⟨hc,hd⟩ := route_chain hr
  have hl : cs.length ≤ k st := by
    by_contra h
    exact hk st (chain_mono (chain_early (chain_short hc (Nat.succ_le_of_lt (not_le.mp h))) (zero_le))
      (Ioc_subset_Ioc_left (zero_le)))
  have hd' : |(x:ℝ)-st| ≤ 4*(cs.length:ℝ) := by exact_mod_cast hd
  have ht : |(x:ℝ)| ≤ |(x:ℝ)-st| + |(st:ℝ)| := by simpa using abs_add_le ((x:ℝ)-st) st
  have hl' : (cs.length:ℝ) ≤ k st := by exact_mod_cast hl
  have := Finset.single_le_sum (f := fun z : ℤ => |(z:ℝ)|+4*(k z:ℝ)) (fun z _ => by positivity) hs
  linarith

theorem counted_reach (hn : Graphical.good n) (hc : countedAt n b hor hor l D i x) :
    |(x:ℝ)| ≤ reachVal n b hor hor l := by
  obtain ⟨t,-,-,h3,h4,k,p,-,-,hp,-,hk,-,hx,-⟩ := hc
  refine le_csSup (reach_bdd hn) ⟨t,x,l.site k,h3.le,h4.le,.inr ⟨k,rfl⟩,?_,rfl⟩
  have hr := past_restrict hp h3 h4
  have h5 : ((Real.toNNReal (hor-t)):ℝ) = hor-t := Real.coe_toNNReal _ (by linarith)
  have hle : Real.toNNReal ((hor:ℝ)-t) ≤ hor := by
    rw [← NNReal.coe_le_coe,h5]; linarith
  have he : Endpoints (pastAxis n b) none (before (-(hor:ℝ)))
      (before (-((Real.toNNReal ((hor:ℝ)-t)):ℝ))) (l.site k) x
      (p.restrict (before (-(hor:ℝ))) (before (-(hor-t)))) := by
    rw [h5]
    exact ⟨hr.1,(site_top hp).trans hk.symm,
      (hr.2 _ ⟨before_mono (by linarith),le_rfl⟩).trans hx⟩
  have h6 := reward_le_pval hn hle he
  intro h0
  rw [pval,h0] at h6
  exact absurd (le_bot_iff.mp h6) WithBot.coe_ne_bot

end TetrominoDeposition.Exchange.Moments
