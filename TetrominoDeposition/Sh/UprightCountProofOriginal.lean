/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Two cuts isolate the old payment and
control any segment in the middle. Adapted from Shells.Count.{Charge,Setup,Original}. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofReplay
public import TetrominoDeposition.Shells.Count.Setup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Room entrance exitLayer window_start window_stop)

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

def pre (p : History) (a : Layer) := p.restrict p.first a
def post (p : History) (c : Layer) := p.restrict c p.last

lemma whole_split (hx : Cutting X) (hp : whole N X p)
    (ha : IsLayer none a) (hc : IsLayer none c) (hw : p.Within a c) (v : ℝ) :
    Ride v X (before 0) a p.start (p.site a) (centred v (pre p a)) (pre p a) ∧
    Ride v X c (after N) (p.site c) p.finish (centred v (post p c)) (post p c) ∧
    centred v p = centred v (pre p a) + centred v (p.restrict a c) +
      centred v (post p c) := by
  obtain ⟨hl,hi,he,hr,he',hk⟩ := splice_outer hx hp ha hc hw
  refine ⟨⟨hl,hi,he,le_rfl⟩,⟨hr,he',hk,le_rfl⟩,?_⟩
  simp only [pre,post,centred_eq,History.duration,pay_three hx hp.1 ha hc hw]
  dsimp only [History.restrict]
  ring

lemma charge_upper (hm : IsGreatest (Scores N X f j) m)
    (hi : (f j).1 i = ↑s) (hk : (f j).2 k = ↑t)
    (hp : Ride v X (before 0) (after N) i k n p) :
    s + t + n + v*N ≤ m := by
  have hl := (top_iff.mp hm).2 p (s+t+pay p)
    ⟨hp.path,s+t,⟨s,t,hp.start.symm ▸ hi,hp.finish.symm ▸ hk,rfl⟩,rfl⟩
  have hg := hp.gain
  rw [centred_eq,History.duration,hp.path.2.1,hp.path.2.2] at hg
  change n ≤ _ - v * (N-0) at hg
  linarith

lemma charge_lower (hm : IsGreatest (Scores N X f j) m)
    (hi : (f j).1 i = ↑s) (hk : (f j).2 k = ↑t)
    (hp : Ride v X (before 0) (after N) i k n p)
    (hl : m - (s + t + n + v*N) ≤ h) :
    Near N X f j h p := by
  refine (near_iff hm).mpr ⟨s+t+pay p,⟨hp.path,s+t,
    ⟨s,t,hp.start.symm ▸ hi,hp.finish.symm ▸ hk,rfl⟩,rfl⟩,?_⟩
  have hg := hp.gain
  rw [centred_eq,History.duration,hp.path.2.1,hp.path.2.2] at hg
  change n ≤ _ - v * (N-0) at hg
  linarith

lemma charge_of_contender (hm : IsGreatest (Scores N X f j) m)
    (hp : Near N X f j h p) (v : ℝ) :
    whole N X p ∧ ∃ s t : ℝ, (f j).1 p.start = ↑s ∧ (f j).2 p.finish = ↑t ∧
      m - (s + t + centred v p + v*N) ≤ h := by
  obtain ⟨_,⟨hw,_,⟨s,t,hi,hk,rfl⟩,rfl⟩,hl⟩ := (near_iff hm).mp hp
  refine ⟨hw,s,t,hi,hk,?_⟩
  rw [centred_eq,History.duration,hw.2.1,hw.2.2]
  change m - (s+t+(_ - v*(N-0))+_) ≤ h
  linarith

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

structure Raised (z : Centre) (b W : ℝ) (X Y : AxisZ) : Prop where
  old : RegularAxis X
  new : RegularAxis Y
  cutOld : Cutting X
  cutNew : Cutting Y
  replay : Replay X Y
  mono : ∀ t w, Launch X t w → Launch Y t w
  extra : ∀ t w, Launch Y t w → ¬ Launch X t w →
    t ∈ Ioo z.1 (z.1+b) ∧ w.1 ∈ siteWindow z.2 W

structure Good (v r B W C : ℝ) (z : Centre) (b L h : ℝ) (X Y : AxisZ) : Prop
    extends Raised z b W X Y where
  positive : 0 < B
  width : 2 ≤ W
  large : 10 ≤ C
  span : b ≤ r/2
  level : 2*(100*C)*B ≤ h
  upper : h ≤ L
  required : Addition.Requirements v B W (100*C) z.1 z.2 b L h Y
  quiet : ∀ w, ¬ Launch X (z.1-2*r) w

lemma Good.unit (g : Good v r B W C z b L h X Y) : 0 < C*B :=
  mul_pos (by linarith [g.large]) g.positive

lemma Good.height (g : Good v r B W C z b L h X Y) : 200*(C*B) ≤ h := by
  linarith only [g.level]

lemma Good.place (g : Good v r B W C z b L h X Y) (hr : 0 < r)
    (ht : time a ∈ Icc z.1 (z.1+b)) (hi : i ∈ siteWindow z.2 (W+1)) :
    InBox r W z (time a) i :=
  ⟨⟨ht.1,by linarith [ht.2,g.span]⟩,
    le_trans (show |(i:ℝ)-z.2| ≤ W+1 from hi) (by linarith [g.width])⟩

lemma Good.silent (g : Good v r B W C z b L h X Y) (hr : 0 < r) :
    ∀ w, ¬ Launch Y (z.1-2*r) w := by
  intro w hw
  have hl := (g.extra _ _ hw (g.quiet _)).1.1
  linarith

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

structure Original (v N r B W C : ℝ) (z : Centre) (X : AxisZ) (f : Rewards) (j : Bool)
    (m : ℝ) (p : History) : Prop where
  top : IsGreatest (Scores N X f j) m
  near : Near N X f j (C*B) p
  band : Narrow r W C z p
  mid : Middle v r B W C z X p

lemma Original.path (o : Original v N r B W C z X f j m p) : whole N X p :=
  (charge_of_contender o.top o.near v).1

lemma Original.outer (o : Original v N r B W C z X f j m p)
    (hx : Cutting X) (hr : Room N r z) :
    let a := entrance r z
    let c := exitLayer r z
    Ride v X (before 0) a p.start (p.site a) (centred v (pre p a)) (pre p a) ∧
    Ride v X c (after N) (p.site c) p.finish (centred v (post p c)) (post p c) ∧
    ∃ s t : ℝ, (f j).1 p.start = ↑s ∧ (f j).2 p.finish = ↑t ∧
      m - 2*(C*B) ≤ s + t + centred v (pre p a) + centred v (post p c) + v*N := by
  obtain ⟨hp,s,t,hi,hk,hd⟩ := charge_of_contender o.top o.near v
  obtain ⟨hl,hr',he⟩ := whole_split hx hp (.inl rfl) (.inr (.inl rfl)) (hr.inside hp) v
  refine ⟨hl,hr',s,t,hi,hk,?_⟩
  have hh : centred v (p.restrict (entrance r z) (exitLayer r z)) ≤ C*B := o.mid.1
  linarith only [he,hh,hd]

lemma replay_refl (X : AxisZ) : Replay X X :=
  fun _ _ _ hp => ⟨_,hp,rfl,rfl,le_rfl,fun _ _ _ => rfl⟩

lemma Original.old_segment (o : Original v N r B W C z X f j m p)
    (hx : Cutting X) (hr : Room N r z) (hb : b ≤ r/2)
    (q : History) (hq : q.Valid X none) (ha : before z.1 ≤ q.first)
    (hc : q.last ≤ after (z.1+b)) (hi : q.start ∈ siteWindow z.2 (4*W))
    (hk : q.finish ∈ siteWindow z.2 (4*W)) : centred v q ≤ 4*(C*B) := by
  have hq' : Ride v X q.first q.last q.start q.finish (centred v q) q :=
    ⟨⟨hq,rfl,rfl⟩,rfl,rfl,le_rfl⟩
  have ht : time q.last ≤ z.1+r :=
    (Interior.time_mono hc).trans (show z.1+b ≤ z.1+r by linarith [hr.pos])
  obtain ⟨hl,hr',s,t,hs,ht',hd⟩ := o.outer hx hr
  obtain ⟨_,he,_⟩ := link_ride (o.mid.2 _ hq.1 _
    ⟨⟨Interior.time_mono ha,(Interior.time_mono hq.2.2.1).trans ht⟩,hi⟩).1 (replay_refl X)
  obtain ⟨_,hf,_⟩ := link_ride (o.mid.2 _ hq.2.1 _
    ⟨⟨Interior.time_mono (ha.trans hq.2.2.1),ht⟩,hk⟩).2 (replay_refl X)
  have hu := charge_upper o.top hs ht'
    ((((hl.join he hx).join hq' hx).join hf hx).join hr' hx)
  linarith only [hd,hu]

end

end TetrominoDeposition.Sh.Upright.Counting
