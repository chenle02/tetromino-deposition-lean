/-
Le Chen. The two rightmost winners meet. Book, Chapter 16. Both pass through the common
site, and near its time neither path has a step, so they agree at a rational time.
-/
module

public import TetrominoDeposition.Exchange.LateCut

@[expose] public section
noncomputable section

open Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (Counts good Time)

variable {X Y : Cell.AxisZ} {n : Counts} {b : Cell.Bits} {s hor : Time} {y w : ℤ}
  {p : History} {l : Ordered.Offers} {W β t : ℝ}

lemma takeWhile_congr' {α : Type*} {f g : α → Bool} {L : List α} (h : ∀ d ∈ L, f d = g d) :
    L.takeWhile f = L.takeWhile g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.takeWhile_cons,h a List.mem_cons_self,
      ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- A path keeps its site for a while before each deterministic time. -/
lemma site_left (hp : p.Valid X none) (t : ℝ) :
    ∀ᶠ u in 𝓝[<] t, p.site (before u) = p.site (before t) := by
  have h : ∀ᶠ u in 𝓝[<] t, ∀ d ∈ {d | d ∈ p.steps},
      (d.post ≤ before u ↔ d.post ≤ before t) := by
    refine (eventually_all_finite (List.finite_toSet p.steps)).mpr fun d hd => ?_
    obtain ⟨-,-,a,-,hr⟩ := hp.2.2.2.2.1 d hd
    obtain ⟨v,e,-,-,hv,-⟩ := required_ordinary.mp hr
    rw [hv]
    rcases lt_or_ge v t with h | h
    · filter_upwards [Ioo_mem_nhdsLT h] with u hu
      exact iff_of_true (PassageAgreement.after_le_before.mpr hu.1)
        (PassageAgreement.after_le_before.mpr h)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact iff_of_false (fun k => (PassageAgreement.after_le_before.mp k).not_ge
        ((le_of_lt hu).trans h)) (fun k => (PassageAgreement.after_le_before.mp k).not_ge h)
  filter_upwards [h] with u hu
  unfold History.site
  rw [takeWhile_congr' fun d hd => decide_eq_decide.mpr (hu d hd)]

/-- Winning sites at a time are the sites of winning paths. -/
lemma win_iff (hn : good n) (hs : s ≤ hor) (hb : mABot n b hor l ≠ ⊥) :
    w ∈ winSitesA n b hor l s ↔ ∃ k g, Whole n b hor g ∧ l.site k = g.start ∧
      ((l.offer k + g.reward:ℝ):WithBot ℝ) = mABot n b hor l ∧
      g.site (before (-(s:ℝ))) = w := by
  have e1 : before (-(hor:ℝ)) ≤ before (-(s:ℝ)) := before_le (neg_le_neg (NNReal.coe_le_coe.mpr hs))
  have e2 : before (-(s:ℝ)) ≤ before 0 := before_le (neg_nonpos.mpr s.coe_nonneg)
  have ez : before (0:ℝ) = before (-((0:Time):ℝ)) := by simp
  constructor
  · rintro ⟨k,x,he⟩
    have h1 : pval n b 0 s x w ≠ ⊥ := fun e => hb (by rw [← he,e]; simp)
    have h2 : pval n b s hor w (l.site k) ≠ ⊥ := fun e => hb (by rw [← he,e]; simp)
    obtain ⟨g1,hg1,hr1⟩ := pval_attained (s := 0) hn bot_le h1
    obtain ⟨g2,hg2,hr2⟩ := pval_attained hn hs h2
    obtain ⟨h3,h4,h5⟩ := join_at hg2 hg1
    refine ⟨k,g2.join g1,whole_iff.mpr h3.1,h3.2.1.symm,?_,h5⟩
    rw [← he,hr1,hr2,h4,← WithBot.coe_add,← WithBot.coe_add]
    congr 1
    push_cast
    ring
  · rintro ⟨k,g,hg,hk,he,rfl⟩
    obtain ⟨h1,h2,h3⟩ := split_at hg (.inl rfl) e1 e2
    rw [ez] at h2
    refine ⟨k,g.finish,le_antisymm ?_ ?_⟩
    · have q1 := reward_le_pval (s := 0) hn bot_le h2
      have q2 := reward_le_pval hn hs h1
      have n1 : pval n b 0 s g.finish (g.site (before (-(s:ℝ)))) ≠ ⊥ := fun e =>
        WithBot.coe_ne_bot (le_bot_iff.mp (e ▸ q1))
      have n2 : pval n b s hor (g.site (before (-(s:ℝ)))) g.start ≠ ⊥ := fun e =>
        WithBot.coe_ne_bot (le_bot_iff.mp (e ▸ q2))
      obtain ⟨g1,hg1,hr1⟩ := pval_attained (s := 0) hn bot_le n1
      obtain ⟨g2,hg2,hr2⟩ := pval_attained hn hs n2
      obtain ⟨h6,h7,-⟩ := join_at hg2 hg1
      have := le_mABot (l := l) hn (whole_iff.mpr h6.1) (hk.trans h6.2.1.symm)
      refine le_trans (le_of_eq ?_) this
      rw [hk,hr1,hr2,h7,← WithBot.coe_add,← WithBot.coe_add]
      congr 1
      push_cast
      ring
    · rw [← he,h3,hk]
      refine le_trans (le_of_eq ?_) (add_le_add (add_le_add le_rfl
        (reward_le_pval (s := 0) hn bot_le h2)) (reward_le_pval hn hs h1))
      rw [← WithBot.coe_add,← WithBot.coe_add]
      congr 1
      push_cast
      ring

/-- The rightmost winner of the slab sits at the rightmost winning site. -/
lemma chosen_pos (hn : good n) (h : Shifted n b hor Y)
    (hp : Selected.Chosen hor l.site l.offer true Y p) :
    ∃ g, Whole n b hor g ∧ p = toSlab hor g ∧
      ∀ s : Time, s ≤ hor → posA n b hor l s = g.site (before (-(s:ℝ))) := by
  obtain ⟨⟨m,v,hm,hv,hz⟩,hmax⟩ := hp
  obtain ⟨g,hg,rfl⟩ := of_slab h hv.1
  obtain ⟨-,k,hk,hv'⟩ := scores_iff.mp hv
  have hb : mABot n b hor l ≠ ⊥ := fun e => by
    have := le_mABot hn hg hk
    rw [e] at this
    exact WithBot.coe_ne_bot (le_bot_iff.mp this)
  have hmv : v = m := by linarith
  have value (j : Fin l.size) (q : History) (hq : Whole n b hor q) (hj : l.site j = q.start) :
      ((l.offer j + q.reward:ℝ):WithBot ℝ) = mABot n b hor l ↔ l.offer j + q.reward = m := by
    have hM : mABot n b hor l = (m:WithBot ℝ) := by
      rcases maximum_slab hn h hb with ⟨-,e⟩ | ⟨u,hu,e⟩
      · exact absurd e hb
      · rcases hm with ⟨e',-⟩ | ⟨u',hu',e'⟩
        · exact absurd ⟨_,hv⟩ (e' ▸ notMem_empty v)
        · rw [e,WithBot.coe_injective e',hu.unique hu']
    rw [hM,WithBot.coe_inj]
  refine ⟨g,hg,rfl,fun s hs => ?_⟩
  have e1 : before (-(hor:ℝ)) ≤ before (-(s:ℝ)) := before_le (neg_le_neg (NNReal.coe_le_coe.mpr hs))
  have e2 : before (-(s:ℝ)) ≤ after 0 := by
    rw [before,after,Prod.Lex.toLex_le_toLex]
    rcases (neg_nonpos.mpr s.coe_nonneg).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h,Fin.zero_le _⟩
  refine IsGreatest.csSup_eq ⟨(win_iff hn hs hb).mpr
    ⟨k,g,hg,hk,(value k g hg hk).mpr (by rw [← hv',hmv]),rfl⟩,?_⟩
  intro w hw
  obtain ⟨j,q,hq,hj,he,rfl⟩ := (win_iff hn hs hb).mp hw
  have hwin : Winner (Diameter.slab 0 hor Y)
      (SplitPrice (fun i s => ∃ k, l.site k = i ∧ l.offer k = s) fun _ => ↑(0:ℝ))
      (toSlab hor q) :=
    ⟨m,m,hm,scores_iff.mpr ⟨toSlab_mem h hq,j,hj,((value j q hq hj).mp he).symm⟩,by ring⟩
  have := hmax _ hwin (moveLayer hor (before (-(s:ℝ)))) ⟨moveLayer_isLayer (.inl rfl),?_⟩
  · simpa only [if_true,toSlab_site] using this
  · obtain ⟨-,hf,hl⟩ := toSlab_mem h hg
    rw [hf,hl,← slab_layers.1,← slab_layers.2]
    exact ⟨moveLayer_le.mpr e1,moveLayer_le.mpr e2⟩

/-- The two ordinary rightmost winners meet by the horizon. -/
theorem winners_meet (hn : good n) (h : Shifted n b hor Y) (hh : 0 < (hor:ℝ))
    (hT : Selected.Together hor W β Y) (hl : ∀ k, l.site k ∈ siteWindow 0 W)
    (hj : l.j ∈ siteWindow 0 W) : MeetBy n b hor hor l := by
  obtain ⟨y,-,hT⟩ := hT
  obtain ⟨-,⟨p,hp⟩,hp'⟩ := hT l.size l.nonempty l.site hl l.offer
  obtain ⟨-,⟨q,hq⟩,hq'⟩ := hT 1 one_pos (fun _ => l.j) (fun _ => hj) (fun _ => 0)
  have yp := hp' p hp
  have yq := hq' q hq
  obtain ⟨g,hg,rfl,hgp⟩ := chosen_pos hn h hp
  obtain ⟨f,hf,rfl,hfp⟩ := chosen_pos (l := single l) hn h hq
  rw [← meetLayer_move,toSlab_site] at yp yq
  have hI : Ioo (-(hor:ℝ)) (-(0.55*(hor:ℝ))) ∈ 𝓝[<] (-(0.55*(hor:ℝ))) :=
    Ioo_mem_nhdsLT (by linarith)
  obtain ⟨e,he,hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp
    (((site_left hg.1 (-(0.55*(hor:ℝ)))).and
      (site_left hf.1 (-(0.55*(hor:ℝ))))).and hI)
  obtain ⟨u,hu1,hu2⟩ := exists_rat_btwn (mem_Iio.mp he)
  obtain ⟨⟨s1,s2⟩,s3,s4⟩ := hs ⟨hu1,hu2⟩
  have hu0 : (0:ℝ) < ((-u:ℚ):ℝ) := by push_cast; linarith
  have huh : ((-u:ℚ):ℝ) ≤ hor := by push_cast; linarith
  have hc : ((((-u:ℚ):ℝ).toNNReal:Time):ℝ) = -(u:ℝ) := by
    rw [Real.coe_toNNReal _ hu0.le]; push_cast; rfl
  have hle : (((-u:ℚ):ℝ).toNNReal:Time) ≤ hor := by
    rw [← NNReal.coe_le_coe,hc]; linarith
  refine ⟨-u,hu0,huh,?_⟩
  rw [← single_posA,hgp _ hle,hfp _ hle,hc,neg_neg,s1,s2]
  exact yp.trans yq.symm

end TetrominoDeposition.Exchange
