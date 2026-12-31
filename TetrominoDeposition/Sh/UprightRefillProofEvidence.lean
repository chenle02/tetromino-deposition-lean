/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. A4 on the translated slab, including both layers
at the first mark. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFaceOffers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Slab

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Shells.Count (whole)
open Films (Sees)
open Exchange.Moments (time_move)
variable {X : AxisZ} {m : Counts} {H : Time} {d : Data} {p q : History} {J : Bool} {c : Layer}
open Exchange.Moments (carry carry_of_on carry_site)

lemma link {v B W C y : ℝ} {a b : Layer} {i k : ℤ} (h : Sees H 0 m X)
    (hb : time b ≤ 0) (hp : path m a b p) (hi : p.start = i) (hk : p.finish = k)
    (hc : cost v p ≤ C*B) (hw : p.Confined none (siteWindow y (C*W))) :
    Counting.Link v B W C y X (moveLayer H a) (moveLayer H b) i k := by
  refine ⟨_,⟨h.across hb hp,?_,?_⟩,?_,?_⟩
  · change p.start-0 = _
    rwa [sub_zero]
  · change (Moments.carry H 0 p).site (moveLayer H p.last) = _
    rw [Moments.carry_site,sub_zero]
    exact hk
  · intro c hon
    obtain ⟨a,ha,rfl⟩ := carry_of_on hon
    rw [Moments.carry_site,sub_zero]
    exact hw _ ha
  · rwa [Films.price]

def whereAt (Q : Box) : Count.Centre := (Q.b.1-3*Q.r,(Q.b.2:ℝ))

lemma evidence {Q : Box} {S : Scales} {v C : ℝ} (hm : good m)
    (h : Sees Q.d.H 0 m X) (hroom : Count.Room Q.d.H (6*Q.r) (whereAt Q))
    (he : Q.Encounter S m v C) :
    Counting.Evidence v Q.d.H (6*Q.r) (S.B (6*Q.r)) (S.W (6*Q.r)) C (whereAt Q) X
      (rewards Q.d.list) := by
  obtain ⟨p,hearly,hp⟩ := he
  let H := (Q.d.H:ℝ)
  let a := (whereAt Q).1
  have hr := hroom.pos
  have ht : a+8*(6*Q.r) ≤ H := hroom.high
  have hl : before (a-2*(6*Q.r)) = moveLayer H Q.left := by
    change before (Q.b.1-3*Q.r-2*(6*Q.r)) = before (Q.b.1-15*Q.r-H+H)
    congr 1
    ring
  have hu : after (a+2*(6*Q.r)) = moveLayer H Q.right := by
    change after (Q.b.1-3*Q.r+2*(6*Q.r)) = after (Q.b.1+9*Q.r-H+H)
    congr 1
    ring
  have hcut : a-2*(6*Q.r) = time Q.left + H := by
    change Q.b.1-3*Q.r-2*(6*Q.r) = Q.b.1-15*Q.r-H+H
    ring
  have hend : time Q.right ≤ 0 := by
    have hu' : a+2*(6*Q.r) = time Q.right + H := congrArg time hu
    linarith
  have hpath (j : Bool) : path m (pre Q.d.H) (pre 0) (p j) := (hp j).1.1
  refine ⟨fun j => toSlab Q.d.H (p j),?_,fun j => ⟨near h hm (hp j).1,?_,?_⟩⟩
  · intro c hc hm'
    change time c ≤ a-2*(6*Q.r) at hc
    have hs : time c < H := by linarith
    refine hearly (moveLayer (-H) c) (by rw [time_move];linarith)
      ⟨on_past (hpath false) hm'.1 hs,on_past (hpath true) hm'.2.1 hs,?_⟩
    simpa only [at_site] using hm'.2.2
  · intro c hc ha
    rw [at_site]
    exact (hp j).2.1 _ ⟨moveLayer_isLayer hc.1,by
      unfold age
      rw [time_move,abs_le]
      change time c ∈ Icc (Q.b.1-3*Q.r-8*(6*Q.r)) (Q.b.1-3*Q.r+8*(6*Q.r)) at ha
      constructor <;> linarith [ha.1,ha.2]⟩
  · unfold Counting.Middle
    dsimp only
    rw [hl,hu,centred,to_subcost]
    refine ⟨neg_le.mp (hp j).2.2.1,fun c hc i hi => ?_⟩
    let x := moveLayer (-H) c
    have he : age Q.d x = time c := by unfold age x; rw [time_move]; dsimp [H];ring
    have hu' : time c ∈ Icc a (a+6*Q.r) := hi.1
    have hb : time x ≤ 0 := by unfold x;rw [time_move];linarith [hu'.2]
    obtain ⟨⟨l,h1,h2,h3,h4,h5⟩,q,h6,h7,h8,h9,h10⟩ :=
      (hp j).2.2.2 x i (moveLayer_isLayer hc) (he.symm ▸ hu') hi.2
    have hx : moveLayer H x = c := moveLayer_neg'
    have hleft := link h hb h1 h2 h3 h4 h5
    have hright := link h hend h6 h7 h8 h9 h10
    rw [hx] at hleft hright
    rw [toSlab_site,toSlab_site]
    exact ⟨hleft,hright⟩

end TetrominoDeposition.Sh.Upright.Refill.Slab
