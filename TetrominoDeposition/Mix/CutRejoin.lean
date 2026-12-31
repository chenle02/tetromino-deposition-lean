/-
Le Chen. Proof of D9 of plan (c): L:mix-cut-rejoin, CutRejoin of Mix/CutRadiiTarget.lean.
After a successful resampling of the cylinder both witnesses are joined again, and an old path
keeps either of its two sides. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutEntry
public import TetrominoDeposition.Mix.CutRadiiTarget
public import TetrominoDeposition.Exchange.OptionsScore
public import TetrominoDeposition.Exchange.OptionsEvidence
public import TetrominoDeposition.Exchange.OptionsKeep
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count

variable {v N r w b w₆ b₆ D₀ B B' D u : ℝ} {y : ℤ} {Y Y' : AxisZ} {f : Rewards}
  {p : Bool → History} {j : Bool}

/-- A connection as a ride, with its confinement. -/
lemma link_ride {X : AxisZ} {W C z : ℝ} {a c : Layer} {i k : ℤ} (h : Link v b W C z X a c i k) :
    ∃ q, Ride v X a c i k (-(C*b)) q ∧ q.Confined none (siteWindow z (C*W)) := by
  obtain ⟨q,hq,hq',hc⟩ := h
  refine ⟨q,⟨hq.1,hq.2.1,hq.2.2,?_⟩,hq'⟩
  unfold History.cost at hc
  unfold History.centered
  linarith

lemma link_mono {X : AxisZ} {W W' C C' z : ℝ} {b' : ℝ} {a c : Layer} {i k : ℤ}
    (h : Link v b W C z X a c i k) (h1 : C*b ≤ C'*b') (h2 : C*W ≤ C'*W') :
    Link v b' W' C' z X a c i k := by
  obtain ⟨q,hq,hq',hc⟩ := h
  exact ⟨q,hq,fun d hd => (hq' d hd).trans h2,hc.trans h1⟩

lemma entry_le_before (hr : 0 < r) : entryLayer u r ≤ before (u-6*r) :=
  Selected.before_mono (by linarith)

lemma after_le_leave (hr : 0 < r) : after (u+6*r) ≤ leaveLayer u r :=
  Selected.after_mono (by linarith)

/-- The outer pieces of the witness p of the class j, with the two maxima. -/
structure Side (v N r b B B' u : ℝ) (Y Y' : AxisZ) (f : Rewards) (j : Bool) (p : History)
    (m m' s t : ℝ) : Prop where
  old : Maximum (whole N Y) (price f j) ↑m
  new : Maximum (whole N Y') (price f j) ↑m'
  path : whole N Y p
  startPrice : (f j).1 p.start = ↑s
  endPrice : (f j).2 p.finish = ↑t
  left : Ride v Y (before 0) (entryLayer u r) p.start (p.site (entryLayer u r))
    ((pre p (entryLayer u r)).centered v) (pre p (entryLayer u r))
  right : Ride v Y (leaveLayer u r) (after N) (p.site (leaveLayer u r)) p.finish
    ((post p (leaveLayer u r)).centered v) (post p (leaveLayer u r))
  loss : m - ((s + (pre p (entryLayer u r)).centered v) +
    (t + (post p (leaveLayer u r)).centered v) + v*N) ≤ (1+B)*b
  gain : m' ≤ (s + (pre p (entryLayer u r)).centered v) +
    (t + (post p (leaveLayer u r)).centered v) + v*N + (2*((1+B)*b) + 3*(B'*b))

lemma Side.outer {m m' s t : ℝ} {q : History} (h : Side v N r b B B' u Y Y' f j q m m' s t) :
    Outer v N Y f j (entryLayer u r) (leaveLayer u r) (q.site (entryLayer u r))
      (q.site (leaveLayer u r)) (s + (pre q (entryLayer u r)).centered v)
      (t + (post q (leaveLayer u r)).centered v) :=
  ⟨⟨_,_,_,_,h.startPrice,h.left,le_rfl⟩,⟨_,_,_,_,h.endPrice,h.right,le_rfl⟩⟩

/-- The two outer pieces of a witness lose at most (1 + B) b, and the new maximum is at most
1 + B + 3B' above the old one. -/
theorem side_of {t₀ e : ℝ} {z : ℤ} (hy : Cutting Y) (hy' : Cutting Y') (hr : 0 < r) (hb : 0 < b)
    (hB : 1 ≤ B) (hB' : 1 ≤ B') (hut : |u - t₀| ≤ r/8) (h0 : 0 ≤ u - 51*r) (hN : u + 45*r ≤ N)
    (hat : Reached N Y f) (hat' : Reached N Y' f) (he : e ≤ b) (hp : CutPair N t₀ e z Y f p)
    (hcost : ∀ j a c, (p j).On none a → (p j).On none c → a ≤ c → |time a - t₀| ≤ 55 * r →
      |time c - t₀| ≤ 55 * r → |((p j).restrict a c).cost v| ≤ B * b)
    (hag : AgreeOff (u-6*r) (u+6*r) (cylinderSites w D y) Y Y')
    (hJ : Joined v r w b D B' u y p Y) (hG : NoGain v r w b D B' u y p Y') (j : Bool) :
    ∃ m m' s t, Side v N r b B B' u Y Y' f j (p j) m m' s t := by
  obtain ⟨m,hm⟩ := hat j
  obtain ⟨m',hm'⟩ := hat' j
  obtain ⟨hw,s,t,hs,ht,hV⟩ := charge_of_contender hm (hp.slack j) v
  obtain ⟨u1,u2⟩ := abs_le.mp hut
  have i1 : IsLayer none (entryLayer u r) := .inl rfl
  have i2 : IsLayer none (leaveLayer u r) := .inr (.inl rfl)
  have k1 : (p j).first ≤ entryLayer u r := hw.2.1.trans_le (Selected.before_mono (by linarith))
  have k2 : leaveLayer u r ≤ (p j).last :=
    (Selected.after_mono (by linarith)).trans_eq hw.2.2.symm
  have k3 : entryLayer u r ≤ leaveLayer u r := (entry_le_before hr).trans
    ((Diameter.splice_before_lt_after _).le.trans
      ((Selected.after_mono (by linarith)).trans (after_le_leave hr)))
  obtain ⟨r1,r2,hsum⟩ := whole_split hy hw i1 i2 ⟨k1,k3,k2⟩ v
  have hc := hcost j _ _ ⟨i1,k1,k3.trans k2⟩ ⟨i2,k1.trans k3,k2⟩ k3
    (show |u-15*r-t₀| ≤ 55*r from abs_le.mpr ⟨by linarith,by linarith⟩)
    (show |u+9*r-t₀| ≤ 55*r from abs_le.mpr ⟨by linarith,by linarith⟩)
  have hc' : ((p j).restrict (entryLayer u r) (leaveLayer u r)).centered v ≤ B*b := by
    have := (abs_le.mp hc).1
    unfold History.cost at this
    unfold History.centered
    linarith
  have hloss : m - ((s + (pre (p j) (entryLayer u r)).centered v) +
      (t + (post (p j) (leaveLayer u r)).centered v) + v*N) ≤ (1+B)*b := by
    rw [hsum] at hV
    linarith
  have hBb : 0 ≤ B'*b := by positivity
  have near (c : Layer) (x : ℤ) (hc : IsLayer none c) (h1 : before (u-6*r) ≤ c)
      (h2 : c ≤ after (u+6*r)) (hx : ∃ i ∈ cylinderSites w D y, |(x:ℝ)-i| ≤ 1) :
      NearCylinder r w D u y c x := by
    have t1 : u-6*r ≤ time c := Interior.time_mono h1
    have t2 : time c ≤ u+6*r := Interior.time_mono h2
    obtain ⟨i,hi,hd⟩ := hx
    have hi : |(i:ℝ)-y| ≤ D*w := hi
    refine ⟨hc,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    linarith [abs_sub_le (x:ℝ) i y]
  have o : Outer v N Y f j (entryLayer u r) (leaveLayer u r) ((p j).site (entryLayer u r))
      ((p j).site (leaveLayer u r)) (s + (pre (p j) (entryLayer u r)).centered v)
      (t + (post (p j) (leaveLayer u r)).centered v) :=
    ⟨⟨_,_,_,_,hs,r1,le_rfl⟩,⟨_,_,_,_,ht,r2,le_rfl⟩⟩
  have hgain := o.max_le hy hy' hag (by linarith) (by linarith) (by linarith) hm hm' hloss
    (by positivity) hBb hBb
    (fun a i ha hl hh hi => (link_ride (hJ j a i (near a i ha hl hh ⟨i,hi,by simp⟩)).2).imp
      fun _ h => h.1)
    (fun c k hc hl hh hk => (link_ride (hJ j c k (near c k hc hl hh hk)).1).imp
      fun _ h => h.1)
    (fun q a c hq hl hh hs' hf => by
      have hac : a ≤ c := hq.2.1 ▸ hq.2.2 ▸ hq.1.2.2.1
      have ia : IsLayer none a := hq.2.1 ▸ hq.1.1
      have ic : IsLayer none c := hq.2.2 ▸ hq.1.2.1
      have := hG a c _ _ hac (.inl (near a _ ia hl (hac.trans hh) ⟨_,hs',by simp⟩))
        (.inl (near c _ ic (hl.trans hac) hh hf)) q ⟨hq,rfl,rfl⟩
      unfold History.cost at this
      unfold History.centered
      linarith)
  exact ⟨m,m',s,t,hm,hm',hw,hs,ht,r1,r2,hloss,by linarith⟩

section Kept

variable {m m' s t h : ℝ} {q₀ q : History}

/-- The sites of a path before and after a cut. -/
lemma pre_site (hy : Cutting Y) (hw : whole N Y q) {a : Layer} (ha : IsLayer none a)
    (h1 : before 0 ≤ a) (h2 : a ≤ after N) {c : Layer} (hc : c ∈ Icc (before 0) a) :
    (pre q a).site c = q.site c :=
  (hy.1 q none hw.1 _ _ hw.1.1 ha ⟨le_rfl,hw.2.1.trans_le h1,h2.trans_eq hw.2.2.symm⟩).2 c
    ⟨hw.2.1.trans_le hc.1,hc.2⟩

lemma post_site (hy : Cutting Y) (hw : whole N Y q) {a : Layer} (ha : IsLayer none a)
    (h1 : before 0 ≤ a) (h2 : a ≤ after N) {c : Layer} (hc : c ∈ Icc a (after N)) :
    (post q a).site c = q.site c :=
  (hy.1 q none hw.1 _ _ ha hw.1.2.1 ⟨hw.2.1.trans_le h1,h2.trans_eq hw.2.2.symm,le_rfl⟩).2 c
    ⟨hc.1,hc.2.trans_eq hw.2.2.symm⟩

lemma near_iff {c : Layer} {x : ℤ} : NearCylinder r w D u y c x ↔
    IsLayer none c ∧ before (u-6*r) ≤ c ∧ c ≤ after (u+6*r) ∧
      x ∈ {x : ℤ | |(x:ℝ)-y| ≤ D*w+1} := by
  constructor
  · rintro ⟨hc,ht,hx⟩
    obtain ⟨t1,t2⟩ := abs_le.mp ht
    have b1 : before (time c) ≤ c := by
      rcases hc with e | e | e
      · exact e.ge
      · exact (Diameter.splice_before_lt_after _).le.trans e.ge
      · exact absurd rfl e.1
    have b2 : c ≤ after (time c) := by
      rcases hc with e | e | e
      · exact e.le.trans (Diameter.splice_before_lt_after _).le
      · exact e.le
      · exact absurd rfl e.1
    exact ⟨hc,(Selected.before_mono (by linarith)).trans b1,
      b2.trans (Selected.after_mono (by linarith)),hx⟩
  · rintro ⟨hc,h1,h2,hx⟩
    have t1 : u-6*r ≤ time c := Interior.time_mono h1
    have t2 : time c ≤ u+6*r := Interior.time_mono h2
    exact ⟨hc,abs_le.mpr ⟨by linarith,by linarith⟩,hx⟩

lemma center_near (hr : 0 < r) (hw : 1 ≤ w) (hD : 30 ≤ D) : NearCylinder r w D u y (before u) y :=
  ⟨.inl rfl,by change |u-u| ≤ _; rw [sub_self,abs_zero]; positivity,
    by rw [sub_self,abs_zero]; positivity⟩

/-- An old path keeps either of its two sides. -/
theorem keeps_side {C : ℝ} (hy : Cutting Y) (hy' : Cutting Y') (hr : 0 < r) (hw : 1 ≤ w)
    (hb : 0 < b) (hB' : 1 ≤ B') (h0 : 0 ≤ u - 51*r) (hN : u + 45*r ≤ N)
    (hs : Side v N r b B B' u Y Y' f j (p j) m m' s t)
    (hag : AgreeOff (u-6*r) (u+6*r) (cylinderSites w D y) Y Y')
    (hJ : Joined v r w b D B' u y p Y) (hJ' : Joined v r w b D B' u y p Y')
    (hC : 2 + 2*B + 5*B' ≤ C) (hCB : B' ≤ C) (hB : 1 ≤ B) (hD : 30 ≤ D)
    (hq : Contender (whole N Y) (price f j) h q) :
    KeepsSide N r w b D C u y f p Y' j h q := by
  obtain ⟨hqw,s₀,t₀,hs₀,ht₀,hV⟩ := charge_of_contender hs.old hq v
  let G : Set ℤ := {x : ℤ | |(x:ℝ)-y| ≤ D*w+1}
  have hBb : 0 ≤ B'*b := by positivity
  have hBb' : 0 ≤ (1+B)*b := by positivity
  have hslack : 2*((1+B)*b) + 5*(B'*b) ≤ C*b := by
    have := mul_le_mul_of_nonneg_right hC hb.le
    linarith
  have hCw : B'*w ≤ C*w := mul_le_mul_of_nonneg_right hCB (by linarith)
  have hFG : cylinderSites w D y ⊆ G := fun i (hi : |(i:ℝ)-y| ≤ D*w) =>
    show |(i:ℝ)-y| ≤ D*w+1 by linarith
  have hFG' : ∀ i ∈ cylinderSites w D y, ∀ k : ℤ, |(k:ℝ)-i| ≤ 1 → k ∈ G :=
    fun i (hi : |(i:ℝ)-y| ≤ D*w) k hk =>
      show |(k:ℝ)-y| ≤ D*w+1 by linarith [abs_sub_le (k:ℝ) i y]
  have h1 : q.first ≤ before (u-6*r) := hqw.2.1.trans_le (Selected.before_mono (by linarith))
  have h2 : after (u+6*r) ≤ q.last := (Selected.after_mono (by linarith)).trans_eq hqw.2.2.symm
  have hon {c : Layer} (hc : q.On none c) : before 0 ≤ c ∧ c ≤ after N :=
    ⟨hqw.2.1 ▸ hc.2.1,hqw.2.2 ▸ hc.2.2⟩
  have hent {c : Layer} : Enters r w D u y q c ↔ InAt (u-6*r) (u+6*r) G q c := by
    constructor
    · exact fun k => near_iff.mp k.2
    · intro k
      exact ⟨⟨k.1,h1.trans k.2.1,k.2.2.1.trans h2⟩,near_iff.mpr k⟩
  have l1 : before 0 ≤ entryLayer u r := Selected.before_mono (by linarith)
  have l2 : leaveLayer u r ≤ after N := Selected.after_mono (by linarith)
  have hl := entry_le_before (u := u) hr
  have hh := after_le_leave (u := u) hr
  have o' := hs.outer.move hag hl hh
  have hloss := hs.loss
  have hgain := hs.gain
  refine ⟨fun hex => ?_,fun hno => ?_⟩
  · replace hex : ∃ c, InAt (u-6*r) (u+6*r) G q c := hex.imp fun _ k => hent.mp k
    constructor
    · -- the old prefix, a connection and the suffix of the witness
      obtain ⟨a,ha,hmin⟩ := first_layer hy hqw.1 h1 h2 hex
      have a1 : before 0 ≤ a := l1.trans (hl.trans ha.2.1)
      have a2 : a ≤ leaveLayer u r := ha.2.2.1.trans hh
      have hpc := entry_before hy hag.symm hFG hqw.1 h1 h2 ha hmin
      obtain ⟨r1,r2,hsum⟩ := whole_split hy hqw ha.1 ha.1
        ⟨hqw.2.1.trans_le a1,le_rfl,(a2.trans l2).trans_eq hqw.2.2.symm⟩ v
      obtain ⟨q1,z1,z2⟩ := Diameter.splice_restrict hy hqw.1 ha.1 ha.1
        ⟨hqw.2.1.trans_le a1,le_rfl,(a2.trans l2).trans_eq hqw.2.2.symm⟩
      have hmid : Ride v Y a a (q.site a) (q.site a) ((q.restrict a a).centered v)
        (q.restrict a a) := ⟨q1,z1,z2,le_rfl⟩
      have hn := near_iff.mpr ha
      obtain ⟨g,hg,-⟩ := link_ride (hJ j a _ hn).1
      have hbd := hs.outer.after_bound hy hs.old ht₀ (hmid.join r2 hy) hg
      obtain ⟨g',hg',hgc⟩ := link_ride (hJ' j a _ hn).2
      have hpre : Ride v Y' (before 0) a q.start (q.site a) ((pre q a).centered v) (pre q a) :=
        ⟨⟨hpc.1,r1.path.2⟩,r1.start,r1.finish,le_rfl⟩
      have hsuf := ride_out hag hs.right (.inr hh)
      obtain ⟨q',hq',w1,w2,w3⟩ := three_rides hy' hpre hg' hsuf
      refine ⟨q',charge_lower hs.new hs₀ hs.endPrice hq' (by linarith),fun c hc =>
        ⟨fun hn' => ?_,fun hn' hcl => ?_,fun hcl => ?_⟩⟩
      · have hca : c ≤ a := (not_le.mp fun k => hn' a k (hent.mpr ha)).le
        rw [w1 c ⟨(hon hc).1,hca⟩]
        exact pre_site hy hqw ha.1 a1 (a2.trans l2) ⟨(hon hc).1,hca⟩
      · obtain ⟨c',hcc,hc'⟩ := hn'
        have hac := (hmin c' (hent.mp hc')).trans hcc
        rw [w2 c ⟨hac,hcl⟩]
        exact (hgc c ⟨hc.1,hg'.path.2.1.trans_le hac,hcl.trans_eq hg'.path.2.2.symm⟩).trans hCw
      · rw [w3 c ⟨hcl,(hon hc).2⟩]
        exact post_site hy hs.path (.inr (.inl rfl)) (a1.trans a2) l2 ⟨hcl,(hon hc).2⟩
    · -- the prefix of the witness, a connection and the old suffix
      obtain ⟨a,ha,hmax,hout⟩ := last_layer hy hqw.1 h1 h2 hex
      have a1 : entryLayer u r ≤ a := hl.trans ha.2.1
      have a2 : a ≤ after N := ha.2.2.1.trans (hh.trans l2)
      have hpc := entry_after hy hag.symm hFG' hqw.1 h1 h2 ha hmax hout
      obtain ⟨r1,r2,hsum⟩ := whole_split hy hqw ha.1 ha.1
        ⟨hqw.2.1.trans_le (l1.trans a1),le_rfl,a2.trans_eq hqw.2.2.symm⟩ v
      obtain ⟨q1,z1,z2⟩ := Diameter.splice_restrict hy hqw.1 ha.1 ha.1
        ⟨hqw.2.1.trans_le (l1.trans a1),le_rfl,a2.trans_eq hqw.2.2.symm⟩
      have hmid : Ride v Y a a (q.site a) (q.site a) ((q.restrict a a).centered v)
        (q.restrict a a) := ⟨q1,z1,z2,le_rfl⟩
      have hn := near_iff.mpr ha
      obtain ⟨g,hg,-⟩ := link_ride (hJ j a _ hn).2
      have hbd := hs.outer.before_bound hy hs.old hs₀ (r1.join hmid hy) hg
      obtain ⟨g',hg',hgc⟩ := link_ride (hJ' j a _ hn).1
      have hpost : Ride v Y' a (after N) (q.site a) q.finish ((post q a).centered v) (post q a) :=
        ⟨⟨hpc.1,r2.path.2⟩,r2.start,r2.finish,le_rfl⟩
      have hpref := ride_out hag hs.left (.inl hl)
      obtain ⟨q',hq',w1,w2,w3⟩ := three_rides hy' hpref hg' hpost
      refine ⟨q',charge_lower hs.new hs.startPrice ht₀ hq' (by linarith),fun c hc =>
        ⟨fun hn' => ?_,fun hn' hcl => ?_,fun hcl => ?_⟩⟩
      · have hca : a ≤ c := (not_le.mp fun k => hn' a k (hent.mpr ha)).le
        rw [w3 c ⟨hca,(hon hc).2⟩]
        exact post_site hy hqw ha.1 (l1.trans a1) a2 ⟨hca,(hon hc).2⟩
      · obtain ⟨c',hcc,hc'⟩ := hn'
        have hac := hcc.trans (hmax c' (hent.mp hc'))
        rw [w2 c ⟨hcl,hac⟩]
        exact (hgc c ⟨hc.1,hg'.path.2.1.trans_le hcl,hac.trans_eq hg'.path.2.2.symm⟩).trans hCw
      · rw [w1 c ⟨(hon hc).1,hcl⟩]
        exact pre_site hy hs.path (.inl rfl) l1 (a1.trans a2) ⟨(hon hc).1,hcl⟩
  · have hv := never_in hag.symm hFG hqw.1 fun c k => hno c (hent.mpr k)
    have hpt := center_near (y := y) (u := u) hr hw hD
    obtain ⟨g₁,hg₁,-⟩ := link_ride (hJ j _ _ hpt).1
    obtain ⟨g₂,hg₂,-⟩ := link_ride (hJ j _ _ hpt).2
    have hup := charge_upper hs.old hs.startPrice hs.endPrice
      ((hs.left.join (hg₁.join hg₂ hy) hy).join hs.right hy)
    exact charge_lower (v := v) hs.new hs₀ ht₀ ⟨⟨hv,hqw.2⟩,rfl,rfl,le_rfl⟩ (by linarith)

end Kept

/-- One class of the evidence in the new field, at the centre (u - 3r, y) and the scale 6r. -/
theorem bridge_of {C t₀ m m' s t : ℝ} {z : ℤ} (hy : Cutting Y) (hy' : Cutting Y')
    (hr : 0 < r) (hw : 1 ≤ w) (hb : 0 < b) (hw₆ : w ≤ w₆) (hw₆' : w₆ ≤ 6*w) (hb₆ : b ≤ b₆)
    (hD : 30 ≤ D) (hB : 1 ≤ B) (hB' : 1 ≤ B') (hut : |u - t₀| ≤ r/8) (hyz : |(y:ℝ)-z| ≤ w)
    (h0 : 0 ≤ u - 51*r) (hN : u + 45*r ≤ N)
    (hsite : ∀ c, (p j).On none c → |time c - t₀| ≤ 55*r → |((p j).site c:ℝ)-z| ≤ B*w)
    (hs : Side v N r b B B' u Y Y' f j (p j) m m' s t)
    (hag : AgreeOff (u-6*r) (u+6*r) (cylinderSites w D y) Y Y')
    (hJ : Joined v r w b D B' u y p Y') (hG : NoGain v r w b D B' u y p Y')
    (hC : 2 + 2*B + 5*B' ≤ C) :
    ∃ M, Bridge v N (6*r) b₆ w₆ C (u-3*r,(y:ℝ)) Y' f j (pre (p j) (entryLayer u r)) M
      (post (p j) (leaveLayer u r)) ((p j).site (entryLayer u r))
      ((p j).site (leaveLayer u r)) := by
  obtain ⟨u1,u2⟩ := abs_le.mp hut
  have e1 : entrance (6*r) (u-3*r,(y:ℝ)) = entryLayer u r := by
    change before (u-3*r-2*(6*r)) = before (u-15*r)
    congr 1; ring
  have e2 : exitLayer (6*r) (u-3*r,(y:ℝ)) = leaveLayer u r := by
    change after (u-3*r+2*(6*r)) = after (u+9*r)
    congr 1; ring
  have l1 : before 0 ≤ entryLayer u r := Selected.before_mono (by linarith)
  have l2 : leaveLayer u r ≤ after N := Selected.after_mono (by linarith)
  have hl := entry_le_before (u := u) hr
  have hh := after_le_leave (u := u) hr
  have l3 : entryLayer u r ≤ leaveLayer u r := hl.trans
    ((Diameter.splice_before_lt_after _).le.trans ((Selected.after_mono (by linarith)).trans hh))
  have hBb : 0 ≤ B'*b := by positivity
  have hBb' : 0 ≤ (1+B)*b := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hbC : C*b ≤ C*b₆ := mul_le_mul_of_nonneg_left hb₆ hC0
  have hwC : C*w ≤ C*w₆ := mul_le_mul_of_nonneg_left hw₆ hC0
  have hslack : 2*((1+B)*b) + 5*(B'*b) ≤ C*b := by
    have := mul_le_mul_of_nonneg_right hC hb.le
    linarith
  have hB'b : B'*b ≤ C*b₆ := (by linarith : B'*b ≤ C*b).trans hbC
  have hB'w : B'*w ≤ C*w₆ :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith : (0:ℝ) ≤ w)).trans hwC
  have hsites (c : Layer) (hc : (p j).On none c) (h1 : u-51*r ≤ time c) (h2 : time c ≤ u+45*r) :
      |((p j).site c:ℝ)-y| ≤ C*w₆ := by
    have k := hsite c hc (abs_le.mpr ⟨by linarith,by linarith⟩)
    have k1 := abs_sub_le ((p j).site c:ℝ) z y
    rw [abs_sub_comm (z:ℝ) y] at k1
    have k2 : (B+1)*w ≤ C*w := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hpt := center_near (y := y) (u := u) hr hw hD
  obtain ⟨g₁,hg₁,hc₁⟩ := link_ride (hJ j _ _ hpt).1
  obtain ⟨g₂,hg₂,hc₂⟩ := link_ride (hJ j _ _ hpt).2
  have hM := hg₁.join hg₂ hy'
  have hMc := hg₁.confine hg₂ hy' hc₁ hc₂
  have hL := ride_out hag hs.left (.inl hl)
  have hR := ride_out hag hs.right (.inr hh)
  have hloss := hs.loss
  have hgain := hs.gain
  have hMg := hM.gain
  refine ⟨g₁.join g₂,?_⟩
  constructor
  · rw [e1]; exact ⟨hL.path,hL.finish⟩
  · rw [e1,e2]; exact ⟨hM.path,hM.start,hM.finish⟩
  · rw [e2]; exact ⟨hR.path,hR.start⟩
  · refine ⟨s,t,m',hL.start.symm ▸ hs.startPrice,hR.finish.symm ▸ hs.endPrice,hs.new,?_⟩
    linarith
  · intro c hc ht
    have c1 : before 0 ≤ c := hL.path.2.1 ▸ hc.2.1
    have c2 : c ≤ entryLayer u r := hL.path.2.2 ▸ hc.2.2
    have t1 : u-3*r-8*(6*r) ≤ time c := ht.1
    have t2 : time c ≤ u-3*r+8*(6*r) := ht.2
    change |((pre (p j) (entryLayer u r)).site c:ℝ)-y| ≤ C*w₆
    rw [pre_site hy hs.path (.inl rfl) l1 (l3.trans l2) ⟨c1,c2⟩]
    exact hsites c ⟨hc.1,hs.path.2.1.trans_le c1,
      (c2.trans (l3.trans l2)).trans_eq hs.path.2.2.symm⟩ (by linarith) (by linarith)
  · exact fun c hc => (hMc c hc).trans hB'w
  · intro c hc ht
    have c1 : leaveLayer u r ≤ c := hR.path.2.1 ▸ hc.2.1
    have c2 : c ≤ after N := hR.path.2.2 ▸ hc.2.2
    have t1 : u-3*r-8*(6*r) ≤ time c := ht.1
    have t2 : time c ≤ u-3*r+8*(6*r) := ht.2
    change |((post (p j) (leaveLayer u r)).site c:ℝ)-y| ≤ C*w₆
    rw [post_site hy hs.path (.inr (.inl rfl)) (l1.trans l3) l2 ⟨c1,c2⟩]
    exact hsites c ⟨hc.1,hs.path.2.1.trans_le ((l1.trans l3).trans c1),
      c2.trans_eq hs.path.2.2.symm⟩ (by linarith) (by linarith)
  · intro q hq
    rw [e1,e2] at hq
    have k := hG _ _ _ _ l3 (.inr ⟨j,.inl rfl,rfl⟩) (.inr ⟨j,.inr rfl,rfl⟩) q hq
    unfold History.cost at k
    unfold History.centered
    linarith
  · intro c hc x hx
    obtain ⟨⟨t1,t2⟩,hx⟩ := hx
    have t1 : u-3*r ≤ time c := t1
    have t2 : time c ≤ u-3*r+6*r := t2
    have hx : |(x:ℝ)-y| ≤ 4*w₆ := hx
    have hDw : 30*w ≤ D*w := mul_le_mul_of_nonneg_right hD (by linarith)
    have hn : NearCylinder r w D u y c x :=
      ⟨hc,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩
    rw [e1,e2]
    exact ⟨link_mono (hJ j c x hn).1 hB'b hB'w,link_mono (hJ j c x hn).2 hB'b hB'w⟩

/-- **L:mix-cut-rejoin.** -/
theorem cutRejoin : CutRejoin := by
  intro Ω _ P F v N r w b w₆ b₆ D₀ B B' η δ t u e z y Y Y' f p hr hw hb hw₆ hw₆' hb₆ hD₀ hB hB'
    hut hyz h0 hN hY hY' hat hat' he hp hR D hag hF hquiet C
  have hy := (cuttingPlanarity _ hY).1
  have hy' := (cuttingPlanarity _ hY').1
  have hC : 2 + 2*B + 5*B' ≤ C := by simp only [C]; linarith
  have hCB : B' ≤ C := by linarith
  have hD : 30 ≤ D := le_max_left _ _
  choose m m' s s' hS using side_of hy hy' hr hb hB hB' hut h0 hN hat hat' he hp hR.costs hag
    hR.joined hF.2
  refine ⟨?_,fun j h q hq => keeps_side hy hy' hr hw hb hB' h0 hN (hS j) hag hR.joined hF.1 hC
    hCB hB hD hq⟩
  choose M hM using fun j => bridge_of hy hy' hr hw hb hw₆ hw₆' hb₆ hD hB hB' hut hyz h0 hN
    (hR.sites j) (hS j) hag hF.1 hF.2 hC
  have l1 : before 0 ≤ entryLayer u r := Selected.before_mono (by linarith)
  have l2 : entryLayer u r ≤ after N := (Selected.before_mono (by linarith : u-15*r ≤ N)).trans
    (Diameter.splice_before_lt_after N).le
  refine evidence_of hy' ⟨by linarith,?_,?_⟩ ?_ hM ?_
  · change 0 ≤ u-3*r-8*(6*r); linarith
  · change u-3*r+8*(6*r) ≤ N; linarith
  · intro k
    change ¬ Launch Y' (u-3*r-2*(6*r)) k
    rw [show u-3*r-2*(6*r) = u-15*r by ring]
    exact (hquiet _ (by simp) k).2
  · intro c hc c1 c2 k
    have c2 : c ≤ entryLayer u r := by
      refine c2.trans_eq ?_
      change before (u-3*r-2*(6*r)) = before (u-15*r)
      congr 1; ring
    have ht : time c ≤ u-15*r := Interior.time_mono c2
    rw [pre_site hy (hS false).path (.inl rfl) l1 l2 ⟨c1,c2⟩,
      pre_site hy (hS true).path (.inl rfl) l1 l2 ⟨c1,c2⟩] at k
    have on (j) : (p j).On none c := ⟨hc,(hS j).path.2.1.trans_le c1,
      (c2.trans l2).trans_eq (hS j).path.2.2.symm⟩
    exact hp.apart c (by linarith [(abs_le.mp hut).2]) ⟨on false,on true,k⟩

end TetrominoDeposition.Mix
