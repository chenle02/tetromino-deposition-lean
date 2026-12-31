/-
Le Chen. No cut of positive weight after half of the horizon. Book, Chapter 16. Both
paths are routed through the common site, and exchanging their first pieces contradicts the
strict labels.
-/
module

public import TetrominoDeposition.Exchange.CommonSlab

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (Counts good Time)

variable {Y : Cell.AxisZ} {n : Counts} {b : Cell.Bits} {hor : Time} {y z : ℤ}
  {p : History} {l : Ordered.Offers} {W β s : ℝ} {o : Cut}

/-- The backward time of the common site. -/
def meetLayer (hor : Time) : Layer := before (-(0.55*(hor:ℝ)))

lemma meetLayer_move : moveLayer (hor:ℝ) (meetLayer hor) = Selected.centre hor := by
  rw [meetLayer,moveLayer_before,Selected.centre]
  congr 1
  ring

lemma before_le {u v : ℝ} (h : u ≤ v) : before u ≤ before v := by
  rw [before,before,Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨h,le_rfl⟩

/-- A contender rerouted through the common site, on the times of the family.
Its site at a cut after half of the horizon is unchanged. -/
lemma rerouted (hn : good n) (h : Shifted n b hor Y) (hh : 0 < (hor:ℝ))
    (hT : ∀ q, Contender (Diameter.slab 0 hor Y) (Free l.site l.offer) β q →
      Selected.Reroute hor Y q y)
    (hp : Whole n b hor p) {k : Fin l.size} (hk : l.site k = p.start)
    (hs : mAVal n b hor l - (l.offer k + p.reward) ≤ β)
    {t : ℝ} (h1 : hor/2 ≤ t) (h2 : t ≤ hor) :
    ∃ q, Whole n b hor q ∧ q.start = p.start ∧ p.reward ≤ q.reward ∧
      q.site (meetLayer hor) = y ∧
      q.site (before (-(hor-t))) = p.site (before (-(hor-t))) := by
  obtain ⟨q',hq',hst,-,hr,hy,-,he⟩ := hT _ (contender_slab hn h hp hk hs)
  obtain ⟨q,hq,rfl⟩ := of_slab h hq'
  refine ⟨q,hq,hst.symm,?_,?_,?_⟩
  · simpa only [toSlab_reward] using hr
  · rwa [← meetLayer_move,toSlab_site] at hy
  · have hm : moveLayer (hor:ℝ) (before (-(hor-t))) = before t := by
      rw [moveLayer_before]; congr 1; ring
    have ha : after (0.49*(hor:ℝ)) ≤ before t :=
      (PassageAgreement.after_le_before).mpr (by linarith)
    have hb : before t ≤ after (hor:ℝ) := by
      rw [before,after,Prod.Lex.toLex_le_toLex]
      rcases h2.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h,Fin.zero_le _⟩
    have h0 : before (0:ℝ) ≤ after (0.49*(hor:ℝ)) := by
      rw [before,after,Prod.Lex.toLex_le_toLex]
      exact .inl (by positivity)
    have cutS {g : History} (hg : Whole n b hor g) :
        ((toSlab hor g).restrict (after (0.49*(hor:ℝ))) (after hor)).site (before t) =
          (toSlab hor g).site (before t) := by
      obtain ⟨hv,hf,hl⟩ := toSlab_mem h hg
      refine ((CuttingPlanarity.cutting Y).1 _ none hv _ _ (.inr (.inl rfl))
        (.inr (.inl rfl)) ⟨by rw [hf]; exact h0,ha.trans hb,?_⟩).2 _ ⟨ha,hb⟩
      rw [hl,zero_add]
    rw [← toSlab_site (hor := hor) (p := q),← toSlab_site (hor := hor) (p := p),hm,
      ← cutS hq,← cutS hp,he]

/-- P:tt-time, the vanishing of late cuts, on the event of P:tt-common. -/
theorem no_late_cut (hn : good n) (h : Shifted n b hor Y) (hh : 0 < (hor:ℝ))
    (hT : Selected.Together hor W β Y) (hsβ : s ≤ β)
    (hl : ∀ k, l.site k ∈ siteWindow 0 W) (hj : l.j ∈ siteWindow 0 W)
    (h1 : (hor:ℝ)/2 ≤ o.1) (h2 : o.1 ≤ hor) (hP : PathsAt n b hor l o s) : False := by
  obtain ⟨y,-,hT⟩ := hT
  obtain ⟨⟨bp,hb1,hb2,-⟩,-,-,k,p,q,hp,hq,hkp,hqj,hpz,hqz,-,hdA,hdJ,hhA,hhJ,hsA,hsJ⟩ := hP
  have hnn : (hor:ℝ).toNNReal = hor := Real.toNNReal_coe
  rw [hnn] at hb1 hb2 hdA hdJ hsA hsJ
  set lay := before (-((hor:ℝ)-o.1)) with hlay
  set r : Time := ((hor:ℝ)-o.1).toNNReal with hr
  have hr' : (r:ℝ) = hor-o.1 := Real.coe_toNNReal _ (sub_nonneg.mpr h2)
  have hrh : r ≤ hor := NNReal.coe_le_coe.mp (by rw [hr']; linarith)
  obtain ⟨p1,hw1,hs1,hr1,hy1,hz1⟩ := rerouted hn h hh (hT l.size l.nonempty l.site hl l.offer).1
    hp hkp (hsA.trans hsβ) h1 h2
  obtain ⟨q1,hw2,hs2,hr2,hy2,hz2⟩ := rerouted (l := single l) (k := (0 : Fin 1)) hn h hh
    (hT 1 one_pos (fun _ => l.j) (fun _ => hj) (fun _ => 0)).1 hq hqj.symm
    (by rw [single_mAVal]; change _ - (0 + (q.reward:ℝ)) ≤ _; rw [zero_add]; exact hsJ.trans hsβ)
    h1 h2
  rw [hpz] at hz1
  rw [hqz] at hz2
  -- the layers in order
  have e1 : before (-(hor:ℝ)) ≤ meetLayer hor := before_le (by linarith)
  have e2 : meetLayer hor ≤ lay := before_le (by linarith)
  have e3 : lay ≤ before 0 := before_le (by linarith)
  have il : IsLayer none lay := .inl rfl
  have im : IsLayer none (meetLayer hor) := .inl rfl
  have lr : lay = before (-(r:ℝ)) := by rw [hr']
  -- old paths at the cut
  obtain ⟨-,-,op⟩ := split_at hp il (e1.trans e2) e3
  obtain ⟨-,-,oq⟩ := split_at hq il (e1.trans e2) e3
  -- new paths at the cut and at the common site
  obtain ⟨a1,a2,a3⟩ := split_at hw1 il (e1.trans e2) e3
  obtain ⟨b1,b2,b3⟩ := split_at hw2 il (e1.trans e2) e3
  have sp (g : History) (hg : Whole n b hor g) :
      (g.restrict (before (-(hor:ℝ))) lay).site (meetLayer hor) = g.site (meetLayer hor) := by
    obtain ⟨hv,hf,hl⟩ := hg
    exact ((CuttingPlanarity.cutting _).1 g none hv _ _ (.inl rfl) il
      ⟨hf.le,e1.trans e2,by rw [hl]; exact e3⟩).2 _ ⟨e1,e2⟩
  obtain ⟨c1,c2,c3⟩ := split_at a1.1 im e1 e2
  obtain ⟨d1,d2,d3⟩ := split_at b1.1 im e1 e2
  rw [sp p1 hw1,hy1,a1.2.1] at c1
  rw [sp p1 hw1,hy1,a1.2.2] at c2
  rw [sp q1 hw2,hy2,b1.2.1] at d1
  rw [sp q1 hw2,hy2,b1.2.2] at d2
  -- continuations are at most the best ones
  have cont {g : History} {u x : ℤ}
      (hg : Endpoints (pastAxis n b) none lay (before 0) u x g) :
      ((g.reward:ℝ):WithBot ℝ) ≤ hMax n b r u := by
    refine (reward_le_pval (s := 0) hn bot_le (t := r) (x := x) ?_).trans
      (pval_le_sMax (hor := r) hn x u)
    rw [← lr]
    simpa using hg
  have ca := cont a2
  have cb := cont b2
  rw [show p1.site lay = o.2 from hz1,← hhA] at ca
  rw [show q1.site lay = o.2+1 from hz2,← hhJ] at cb
  have ca' := WithBot.coe_le_coe.mp ca
  have cb' := WithBot.coe_le_coe.mp cb
  -- exchange the first pieces
  obtain ⟨f1,f2,-⟩ := join_at d1 c2
  obtain ⟨g1,g2,-⟩ := join_at c1 d2
  rw [show p1.site lay = o.2 from hz1,hs2,hqj,lr] at f1
  rw [show q1.site lay = o.2+1 from hz2,hs1,← hkp,lr] at g1
  have vj : (_:WithBot ℝ) ≤ dJ n b r hor l o.2 := reward_le_pval hn hrh f1
  have va := le_dA hn hrh g1
  have w1 := (add_le_add_left vj (bp:WithBot ℝ)).trans_lt hb1
  have w2 := va.trans_lt hb2
  rw [← hdA] at w1
  rw [← hdJ] at w2
  have w1' := WithBot.coe_lt_coe.mp w1
  have w2' := WithBot.coe_lt_coe.mp w2
  beta_reduce at w1' w2'
  rw [← lr,f2] at w1'
  rw [← lr,g2] at w2'
  have r1 : (p.reward:ℝ) ≤ p1.reward := Int.cast_le.mpr hr1
  have r2 : (q.reward:ℝ) ≤ q1.reward := Int.cast_le.mpr hr2
  rw [op,a3,c3] at r1
  rw [oq,b3,d3] at r2
  push_cast at *
  linarith

end TetrominoDeposition.Exchange
