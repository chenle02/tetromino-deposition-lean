/-
Le Chen. The slab of P:tt-common read on the times of the price family, and the
exclusion of late cuts of positive weight. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.PathMaxima
public import TetrominoDeposition.Shells.Selected.Common
public import TetrominoDeposition.Shells.AxisShift.Coordinates

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (Counts good Time)

variable {X Y : Cell.AxisZ} {n : Counts} {b : Cell.Bits} {r hor : Time} {i x y z : ℤ}
  {p q : History} {l : Ordered.Offers} {a c m : Layer} {W β s : ℝ} {o : Cut}

lemma split_at (hp : p.Across X none a c) (hm : IsLayer none m) (h1 : a ≤ m) (h2 : m ≤ c) :
    Endpoints X none a m p.start (p.site m) (p.restrict a m) ∧
    Endpoints X none m c (p.site m) p.finish (p.restrict m c) ∧
    p.reward = (p.restrict a m).reward + (p.restrict m c).reward := by
  obtain ⟨hv,rfl,rfl⟩ := hp
  obtain ⟨hA,hB,hC⟩ := CuttingPlanarity.cutting X
  obtain ⟨ha,has⟩ := hA p none hv _ _ hv.1 hm ⟨le_rfl,h1,h2⟩
  obtain ⟨hc,hcs⟩ := hA p none hv _ _ hm hv.2.1 ⟨h1,h2,le_rfl⟩
  have hj := hB p none hv m ⟨hm,h1,h2⟩
  have hf : (p.restrict p.first m).finish = p.site m := has m ⟨h1,le_rfl⟩
  have hs : (p.restrict p.first m).start = p.start := by
    have := congrArg History.start hj
    exact this
  refine ⟨⟨ha,hs,hf⟩,⟨hc,rfl,hcs _ ⟨h2,le_rfl⟩⟩,?_⟩
  have hr := (hC _ _ none ha.1 hc.1 rfl hf).2.1
  rwa [hj] at hr

lemma join_at (hp : Endpoints X none a m i y p) (hq : Endpoints X none m c y x q) :
    Endpoints X none a c i x (p.join q) ∧ (p.join q).reward = p.reward + q.reward ∧
      (p.join q).site m = y := by
  obtain ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩ := hp
  obtain ⟨⟨hq,hf,rfl⟩,hs,rfl⟩ := hq
  obtain ⟨hA,-,hC⟩ := CuttingPlanarity.cutting X
  obtain ⟨hj,hr,h1,h2⟩ := hC p q none hp hq hf.symm hs.symm
  have hl : p.last ≤ q.last := hf ▸ hq.2.2.1
  have hw := (hA _ none hj.1 q.first q.last hq.1 hq.2.1
    ⟨by rw [hf]; exact hp.2.2.1,hq.2.2.1,le_rfl⟩).2
  rw [h2] at hw
  have hw' := (hA _ none hj.1 p.first p.last hp.1 hp.2.1 ⟨le_rfl,hp.2.2.1,hl⟩).2
  rw [h1] at hw'
  exact ⟨⟨hj,rfl,(hw _ ⟨hq.2.2.1,le_rfl⟩).symm⟩,hr,(hw' _ ⟨hp.2.2.1,le_rfl⟩).symm⟩

/-- The shifted axis: its slab from 0 is the past of the price family. -/
def Shifted (n : Counts) (b : Cell.Bits) (hor : Time) (Y : Cell.AxisZ) : Prop :=
  ∀ t : ℝ, t ≤ 0 → ∀ i e, Launch Y (t+hor) (i,e) ↔ Launch (pastAxis n b) t (i,e)

/-- Change the last layer only. -/
def endAt (c : Layer) (p : History) : History := ⟨p.first,c,p.start,p.steps⟩

lemma zero_step {t : ℝ} {k : Cell.Tag} (h : Launch X t k) : t ≠ 0 := by
  rintro rfl
  exact AxisShift.no_zero X k h

lemma extend_end (hp : p.Across X none a (before 0)) :
    (endAt (after 0) p).Across X none a (after 0) := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,rfl,hl⟩ := hp
  have h0 : before (0:ℝ) ≤ after 0 := by
    rw [before,after,Prod.Lex.toLex_le_toLex]; simp
  rw [hl] at h2 h3 h5 h6
  refine ⟨⟨h1,.inr (.inl rfl),h3.trans h0,h4,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨ha,hb,hc⟩ := h5 d hd
    exact ⟨ha,hb.trans h0,hc⟩
  · intro u v k hu hv hr
    refine h6 u v k hu ?_ hr
    obtain ⟨t,e,hL,rfl,rfl,rfl⟩ := required_ordinary.mp hr
    have ht := zero_step hL
    change after t ≤ after 0 at hv
    rw [after,after,Prod.Lex.toLex_le_toLex] at hv
    rw [after,before,Prod.Lex.toLex_le_toLex]
    simp only [ht,false_and,or_false] at hv
    exact .inl hv

lemma shrink_end (h0' : a ≤ before 0) (hp : p.Across X none a (after 0)) :
    (endAt (before 0) p).Across X none a (before 0) := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,rfl,hl⟩ := hp
  have h0 : before (0:ℝ) ≤ after 0 := by
    rw [before,after,Prod.Lex.toLex_le_toLex]; simp
  rw [hl] at h5 h6
  refine ⟨⟨h1,.inl rfl,h0',h4,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨ha,hb,u,hu,hr⟩ := h5 d hd
    refine ⟨ha,?_,u,hu,hr⟩
    obtain ⟨t,e,hL,-,hpost,-⟩ := required_ordinary.mp hr
    have ht := zero_step hL
    change d.post ≤ before 0
    rw [hpost,after,after,Prod.Lex.toLex_le_toLex] at hb
    rw [hpost,after,before,Prod.Lex.toLex_le_toLex]
    simp only [ht,false_and,or_false] at hb
    exact .inl hb
  · intro u v k hu hv hr
    exact h6 u v k hu (le_trans hv h0) hr

/-- A path of the price family on the slab from 0 to hor. -/
def toSlab (hor : Time) (p : History) : History := movePath hor (endAt (after 0) p)

lemma toSlab_site (c : Layer) : (toSlab hor p).site (moveLayer hor c) = p.site c :=
  movePath_site _

lemma toSlab_reward : (toSlab hor p).reward = p.reward := movePath_reward

lemma same_launches (h : Shifted n b hor Y) (a : Layer) :
    SameLaunches hor a (after 0) (pastAxis n b) Y := by
  intro t i e _ ht
  rw [after,after,Prod.Lex.toLex_le_toLex] at ht
  exact h t (by rcases ht with h | h; exacts [le_of_lt h,h.1.le]) i e

lemma slab_layers : moveLayer hor (before (-(hor:ℝ))) = before 0 ∧
    moveLayer (hor:ℝ) (after 0) = after (0+(hor:ℝ)) := by
  rw [moveLayer_before,moveLayer_after]; simp

lemma toSlab_mem (h : Shifted n b hor Y) (hp : Whole n b hor p) :
    Diameter.slab 0 hor Y (toSlab hor p) := by
  have := movePath_across (extend_end hp) (same_launches h _)
  rwa [slab_layers.1,slab_layers.2] at this

lemma of_slab (h : Shifted n b hor Y) (hq : Diameter.slab 0 hor Y q) :
    ∃ p, Whole n b hor p ∧ q = toSlab hor p := by
  unfold Diameter.slab at hq
  rw [← (slab_layers (hor := hor)).1,← slab_layers.2] at hq
  obtain ⟨p,hp,rfl⟩ := of_moved (same_launches h _) hq
  have h0 : before (-(hor:ℝ)) ≤ before 0 := by
    rw [before,before,Prod.Lex.toLex_le_toLex]
    rcases (neg_nonpos.mpr hor.coe_nonneg).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h,le_rfl⟩
  refine ⟨endAt (before 0) p,shrink_end h0 hp,?_⟩
  obtain ⟨-,-,hl⟩ := hp
  unfold toSlab endAt
  rw [← hl]

lemma scores_iff {v : ℝ} : Scores (Diameter.slab 0 hor Y)
    (Free l.site l.offer) (toSlab hor p) v ↔ Diameter.slab 0 hor Y (toSlab hor p) ∧
      ∃ k, l.site k = p.start ∧ v = l.offer k + p.reward := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨u,⟨u1,u2,⟨k,hk,rfl⟩,hu,rfl⟩,rfl⟩
    have : u2 = 0 := (WithBot.coe_injective hu).symm
    exact ⟨k,hk,by rw [this,add_zero,toSlab_reward]⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨l.offer k,⟨l.offer k,0,⟨k,hk,rfl⟩,rfl,(add_zero _).symm⟩,by rw [toSlab_reward]⟩

lemma maximum_slab (hn : good n) (h : Shifted n b hor Y) (hb : mABot n b hor l ≠ ⊥) :
    Maximum (Diameter.slab 0 hor Y) (Free l.site l.offer) (mABot n b hor l) := by
  obtain ⟨k,p,hp,hk,he⟩ := mABot_attained hn hb
  refine .inr ⟨_,⟨⟨_,scores_iff.mpr ⟨toSlab_mem h hp,k,hk,rfl⟩⟩,?_⟩,he⟩
  rintro v ⟨q,hq⟩
  obtain ⟨q,hw,rfl⟩ := of_slab h hq.1
  obtain ⟨-,j,hj,rfl⟩ := scores_iff.mp hq
  exact WithBot.coe_le_coe.mp ((le_mABot hn hw hj).trans he.le)

lemma contender_slab (hn : good n) (h : Shifted n b hor Y) (hp : Whole n b hor p)
    {k : Fin l.size} (hk : l.site k = p.start)
    (hs : mAVal n b hor l - (l.offer k + p.reward) ≤ β) :
    Contender (Diameter.slab 0 hor Y) (Free l.site l.offer) β (toSlab hor p) := by
  have hb : mABot n b hor l ≠ ⊥ := fun e => by
    have := le_mABot hn hp hk
    rw [e] at this
    exact absurd (le_bot_iff.mp this) WithBot.coe_ne_bot
  have he : mABot n b hor l = ((mAVal n b hor l:ℝ):WithBot ℝ) := by
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [mAVal,← hv]
    rfl
  refine ⟨_,⟨mAVal n b hor l,_,he ▸ maximum_slab hn h hb,
    scores_iff.mpr ⟨toSlab_mem h hp,k,hk,rfl⟩,rfl⟩,hs⟩

end TetrominoDeposition.Exchange
