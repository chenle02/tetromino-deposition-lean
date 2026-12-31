/-
Le Chen. One side of an old near-maximal path is kept when the clocks in the box
change. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsKeepTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

/-- Three consecutive pieces, with the sites of each. -/
lemma three_rides {Y : AxisZ} {v d e g : ℝ} {a₀ a₁ a₂ a₃ : Layer} {i₀ i₁ i₂ i₃ : ℤ}
    {p q w : History} (hy : Cutting Y) (h1 : Ride v Y a₀ a₁ i₀ i₁ d p)
    (h2 : Ride v Y a₁ a₂ i₁ i₂ e q) (h3 : Ride v Y a₂ a₃ i₂ i₃ g w) :
    ∃ z, Ride v Y a₀ a₃ i₀ i₃ (d+e+g) z ∧ (∀ c ∈ Icc a₀ a₁, z.site c = p.site c) ∧
      (∀ c ∈ Icc a₁ a₂, z.site c = q.site c) ∧ ∀ c ∈ Icc a₂ a₃, z.site c = w.site c := by
  have l1 : a₀ ≤ a₁ := h1.path.2.1 ▸ h1.path.2.2 ▸ h1.path.1.2.2.1
  have l2 : a₁ ≤ a₂ := h2.path.2.1 ▸ h2.path.2.2 ▸ h2.path.1.2.2.1
  have h := h1.join h2 hy
  refine ⟨_,h.join h3 hy,fun c hc => ?_,fun c hc => ?_,(h.sites h3 hy).2⟩
  · rw [(h.sites h3 hy).1 c ⟨hc.1,hc.2.trans l2⟩,(h1.sites h2 hy).1 c hc]
  · rw [(h.sites h3 hy).1 c ⟨l1.trans hc.1,hc.2⟩,(h1.sites h2 hy).2 c hc]

lemma ride_of_link {X : AxisZ} {v b W C : ℝ} {y : ℝ} {a c : Layer} {i k : ℤ}
    (h : Link v b W C y X a c i k) :
    ∃ q, Ride v X a c i k (-(C*b)) q ∧ q.Confined none (siteWindow y (C*W)) := by
  obtain ⟨p,hp,hq,hc⟩ := h
  refine ⟨p,⟨hp.1,hp.2.1,hp.2.2,?_⟩,hq⟩
  unfold History.cost at hc
  unfold History.centered
  linarith

/-- X08, M7. -/
theorem keepSupply : KeepSupply := by
  intro v N r W K C C₀ A D b u lo hi y F X Y f L R i k s t h j e p hp
  obtain ⟨X₀,hX,hsX⟩ := h.scaleX
  obtain ⟨Y₀,hY,hsY⟩ := h.scaleY
  obtain ⟨m,hm,hD⟩ := h.old.loss j
  obtain ⟨m',hm'⟩ := h.reached j
  have hcx := h.cutX
  have hcy := h.cutY
  have hu := h.start
  have hab := h.order
  have hv := h.stop
  have hK := h.width
  have hP := h.old.pieces j
  have hr0 := h.room.pos
  have hl0 := h.room.low
  have hh0 := h.room.high
  change 0 ≤ u-8*r at hl0
  change u+8*r ≤ N at hh0
  have he0 : 0 ≤ C₀*b := mul_nonneg h.const hX.price
  have e1 : time (entrance r (u,(y:ℝ))) = u-2*r := rfl
  have e2 : time (exitLayer r (u,(y:ℝ))) = u+2*r := rfl
  have i1 : IsLayer none (entrance r (u,(y:ℝ))) := .inl rfl
  have i2 : IsLayer none (exitLayer r (u,(y:ℝ))) := .inr (.inl rfl)
  have t1 : |time (entrance r (u,(y:ℝ))) - u| ≤ 2*r := by
    rw [e1]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have t2 : |time (exitLayer r (u,(y:ℝ))) - u| ≤ 2*r := by
    rw [e2]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  -- the new maximum, and the old one from below
  have hG := hP.max_le hcx hcy h.agree hX hsX hY hsY h.const h.room hu hab hv h.box hK
    (h.old.enter j) (h.old.leave j) hm hm' hD h.loss
  obtain ⟨M,hM,-⟩ := hX.middle hsX (h.old.enter j) (h.old.leave j)
  have hlow := (hP.outer.whole_ge hcx hm hM).1
  have hQ := hP.move h.agree (show u-2*r ≤ lo by linarith) (show hi ≤ u+2*r by linarith)
  obtain ⟨hw,s₀,t₀,hs,ht,hV⟩ := charge_of_contender hm hp v
  have h1 : p.first ≤ before lo := hw.2.1.trans_le (Selected.before_mono (by linarith))
  have h2 : after hi ≤ p.last := (Selected.after_mono (by linarith)).trans_eq hw.2.2.symm
  rcases enter hcx h.agree.symm hw.1 h1 h2 hab with
    hp' | ⟨a,c,ha,hc,hin,hla,hch,hsa,⟨x,hx,hxc⟩,hl,hr⟩
  · -- the path avoids the box
    have hq : Contender (whole N Y) (price f j) (e + (2*D + 5*(C₀*b))) p :=
      charge_lower hm' hs ht ⟨⟨hp',hw.2⟩,rfl,rfl,le_rfl⟩ (by linarith)
    exact ⟨⟨p,hq,fun _ _ => rfl,fun _ _ => .inl rfl⟩,⟨p,hq,fun _ _ => rfl,fun _ _ => .inl rfl⟩⟩
  obtain ⟨r1,r2,hsum⟩ := whole_split hcx hw ha hc hin v
  obtain ⟨q1,z1,z2⟩ := Diameter.splice_restrict hcx hw.1 ha hc hin
  have hmid : Ride v X a c (p.site a) (p.site c) ((p.restrict a c).centered v) (p.restrict a c) :=
    ⟨q1,z1,z2,le_rfl⟩
  have rng (d : Layer) (hl : before lo ≤ d) (hh : d ≤ after hi) : lo ≤ time d ∧ time d ≤ hi :=
    ⟨Interior.time_mono hl,Interior.time_mono hh⟩
  obtain ⟨a1,a2⟩ := rng a hla (hin.2.1.trans hch)
  obtain ⟨c1,c2⟩ := rng c (hla.trans hin.2.1) hch
  have ta : |time a - u| ≤ 2*r := abs_le.mpr ⟨by linarith,by linarith⟩
  have tc : |time c - u| ≤ 2*r := abs_le.mpr ⟨by linarith,by linarith⟩
  have na : |(p.site a:ℝ)-y| ≤ K*W := (h.box _ hsa).trans (by linarith)
  have nc : |(p.site c:ℝ)-y| ≤ K*W :=
    ((abs_sub_le _ (x:ℝ) _).trans (add_le_add hxc (h.box x hx))).trans (by linarith)
  have hac : a ≤ after hi := hin.2.1.trans hch
  constructor
  · -- the prefix of p, a connection and the old suffix
    obtain ⟨g,hg,-⟩ := ride_of_link (hX.link_at hsX i1 ha t1 ta (by rw [e1]; linarith)
      (h.old.enter j) na)
    have hb := hP.outer.after_bound hcx hm ht (hmid.join r2 hcx) hg
    obtain ⟨g',hg',hgc⟩ := ride_of_link (hY.link_at hsY ha i2 ta t2 (by rw [e2]; linarith)
      na (h.old.leave j))
    have hpre : Ride v Y (before 0) a p.start (p.site a) ((pre p a).centered v) (pre p a) :=
      ⟨⟨hl.1,r1.path.2⟩,r1.start,r1.finish,le_rfl⟩
    obtain ⟨q,hq,w1,w2,w3⟩ := three_rides hcy hpre hg' hQ.right
    have hps (d : Layer) (hd : d ∈ Icc (before 0) a) : q.site d = p.site d :=
      (w1 d hd).trans ((hcx.1 p none hw.1 _ _ hw.1.1 ha ⟨le_rfl,h1.trans hla,hin.2.1.trans hin.2.2⟩).2
        d ⟨hw.2.1.trans_le hd.1,hd.2⟩)
    refine ⟨q,charge_lower hm' hs hQ.endPrice hq (by linarith),
      fun d hd => hps d ⟨hd.1,hd.2.trans hla⟩,fun d hd => ?_⟩
    have d1 : before 0 ≤ d := hq.path.2.1 ▸ hd.2.1
    have d2 : d ≤ after N := hq.path.2.2 ▸ hd.2.2
    rcases le_total d a with k1 | k1
    · exact .inl (hps d ⟨d1,k1⟩)
    rcases le_total d (exitLayer r (u,(y:ℝ))) with k2 | k2
    · refine .inr (.inr ?_)
      rw [w2 d ⟨k1,k2⟩]
      exact hgc d ⟨hd.1,hg'.path.2.1.trans_le k1,k2.trans_eq hg'.path.2.2.symm⟩
    · exact .inr (.inl ⟨⟨hd.1,hQ.right.path.2.1.trans_le k2,d2.trans_eq hQ.right.path.2.2.symm⟩,
        w3 d ⟨k2,d2⟩⟩)
  · -- the old prefix, a connection and the suffix of p
    obtain ⟨g,hg,-⟩ := ride_of_link (hX.link_at hsX hc i2 tc t2 (by rw [e2]; linarith)
      nc (h.old.leave j))
    have hb := hP.outer.before_bound hcx hm hs (r1.join hmid hcx) hg
    obtain ⟨g',hg',hgc⟩ := ride_of_link (hY.link_at hsY i1 hc t1 tc (by rw [e1]; linarith)
      (h.old.enter j) nc)
    have hpost : Ride v Y c (after N) (p.site c) p.finish ((post p c).centered v) (post p c) :=
      ⟨⟨hr.1,r2.path.2⟩,r2.start,r2.finish,le_rfl⟩
    obtain ⟨q,hq,w1,w2,w3⟩ := three_rides hcy hQ.left hg' hpost
    have hps (d : Layer) (hd : d ∈ Icc c (after N)) : q.site d = p.site d :=
      (w3 d hd).trans ((hcx.1 p none hw.1 _ _ hc hw.1.2.1 ⟨hin.1.trans hin.2.1,hch.trans h2,le_rfl⟩).2
        d ⟨hd.1,hd.2.trans_eq hw.2.2.symm⟩)
    refine ⟨q,charge_lower hm' hQ.startPrice ht hq (by linarith),
      fun d hd => hps d ⟨hch.trans hd.1,hd.2⟩,fun d hd => ?_⟩
    have d1 : before 0 ≤ d := hq.path.2.1 ▸ hd.2.1
    have d2 : d ≤ after N := hq.path.2.2 ▸ hd.2.2
    rcases le_total c d with k1 | k1
    · exact .inl (hps d ⟨k1,d2⟩)
    rcases le_total (entrance r (u,(y:ℝ))) d with k2 | k2
    · refine .inr (.inr ?_)
      rw [w2 d ⟨k2,k1⟩]
      exact hgc d ⟨hd.1,hg'.path.2.1.trans_le k2,k1.trans_eq hg'.path.2.2.symm⟩
    · exact .inr (.inl ⟨⟨hd.1,hQ.left.path.2.1.trans_le d1,k2.trans_eq hQ.left.path.2.2.symm⟩,
        w1 d ⟨d1,k2⟩⟩)

end TetrominoDeposition.Exchange
