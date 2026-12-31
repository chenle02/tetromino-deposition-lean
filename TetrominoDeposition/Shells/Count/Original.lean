/-
Le Chen. The original prices and the value outside the middle. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Setup
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

structure Original (v N r B W C : ℝ) (z : Centre) (X : AxisZ) (f : Rewards) (j : Bool)
    (m : ℝ) (p : History) : Prop where
  top : Maximum (whole N X) (price f j) ↑m
  near : Contender (whole N X) (price f j) (C*B) p
  band : Narrow r W C z p
  mid : Middle v r B W C z X p

lemma Original.path (o : Original v N r B W C z X f j m p) : whole N X p :=
  (charge_of_contender o.top o.near v).1

lemma Original.outer (o : Original v N r B W C z X f j m p)
    (hx : Cutting X) (hr : Room N r z) :
    let a := entrance r z
    let c := exitLayer r z
    Ride v X (before 0) a p.start (p.site a) ((pre p a).centered v) (pre p a) ∧
    Ride v X c (after N) (p.site c) p.finish ((post p c).centered v) (post p c) ∧
    ∃ s t : ℝ, (f j).1 p.start = ↑s ∧ (f j).2 p.finish = ↑t ∧
      m - 2*(C*B) ≤ s + t + (pre p a).centered v + (post p c).centered v + v*N := by
  obtain ⟨hp,s,t,hi,hk,hd⟩ := charge_of_contender o.top o.near v
  obtain ⟨hl,hr',he⟩ := whole_split hx hp (.inl rfl) (.inr (.inl rfl)) (hr.inside hp) v
  refine ⟨hl,hr',s,t,hi,hk,?_⟩
  have hh : (p.restrict (entrance r z) (exitLayer r z)).centered v ≤ C*B := o.mid.1
  linarith only [he,hh,hd]

lemma replay_refl (X : AxisZ) : Replay X X :=
  fun _ _ _ hp => ⟨_,hp,rfl,rfl,le_rfl,fun _ _ _ => rfl⟩

lemma Original.old_segment (o : Original v N r B W C z X f j m p)
    (hx : Cutting X) (hr : Room N r z) (hb : b ≤ r/2)
    (q : History) (hq : q.Valid X none) (ha : before z.1 ≤ q.first)
    (hc : q.last ≤ after (z.1+b)) (hi : q.start ∈ siteWindow z.2 (4*W))
    (hk : q.finish ∈ siteWindow z.2 (4*W)) : q.centered v ≤ 4*(C*B) := by
  have hq' : Ride v X q.first q.last q.start q.finish (q.centered v) q :=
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

end TetrominoDeposition.Shells.Count
