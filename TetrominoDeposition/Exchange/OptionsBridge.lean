/-
Le Chen. The bridge of one class, from the outer pieces of an old witness which stay in
the window and the path estimates of the new system. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsClauses
public import TetrominoDeposition.Exchange.OptionsScore
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

/-- The outer pieces of a witness of the class j, with their values and windows. The
cuts are those of the count, at the centre z and the scale r. -/
structure Pieces (v N r W C : ℝ) (z : Centre) (X : AxisZ) (f : Rewards) (j : Bool)
    (L R : History) (i k : ℤ) (s t : ℝ) : Prop where
  left : Ride v X (before 0) (entrance r z) L.start i (L.centered v) L
  right : Ride v X (exitLayer r z) (after N) k R.finish (R.centered v) R
  startPrice : (f j).1 L.start = ↑s
  endPrice : (f j).2 R.finish = ↑t
  low : ∀ c, L.On none c → time c ∈ Icc (z.1-8*r) (z.1+8*r) → L.site c ∈ siteWindow z.2 (C*W)
  high : ∀ c, R.On none c → time c ∈ Icc (z.1-8*r) (z.1+8*r) → R.site c ∈ siteWindow z.2 (C*W)

variable {X Y : AxisZ} {v N r W C K b m m' G s t u lo hi : ℝ} {z : Centre} {F : Set ℤ}
  {f : Rewards} {j : Bool} {L R : History} {i k y : ℤ}

lemma Pieces.outer (h : Pieces v N r W C z X f j L R i k s t) :
    Outer v N X f j (entrance r z) (exitLayer r z) i k (s + L.centered v) (t + R.centered v) :=
  ⟨⟨_,s,_,L,h.startPrice,h.left,le_rfl⟩,⟨_,t,_,R,h.endPrice,h.right,le_rfl⟩⟩

/-- New clocks between the two cuts do not change the pieces. -/
theorem Pieces.move (h : Pieces v N r W C z X f j L R i k s t) (hag : AgreeOff lo hi F X Y)
    (h1 : z.1-2*r ≤ lo) (h2 : hi ≤ z.1+2*r) : Pieces v N r W C z Y f j L R i k s t :=
  ⟨ride_out hag h.left (.inl (Selected.before_mono h1)),
    ride_out hag h.right (.inr (Selected.after_mono h2)),h.startPrice,h.endPrice,h.low,h.high⟩

/-- Larger constant, same pieces. -/
lemma Pieces.mono {C' : ℝ} (h : Pieces v N r W C z X f j L R i k s t) (hW : 0 ≤ W)
    (hC : C ≤ C') : Pieces v N r W C' z X f j L R i k s t := by
  have hm := mul_le_mul_of_nonneg_right hC hW
  exact ⟨h.left,h.right,h.startPrice,h.endPrice,fun c hc ht => (h.low c hc ht).trans hm,
    fun c hc ht => (h.high c hc ht).trans hm⟩

/-- The bridge. Here X₀ is the system Y seen from the centre, which satisfies the path
estimates with the constant C₀, and G bounds the new maximum by the pieces. -/
theorem Pieces.bridge {C₀ : ℝ} {X₀ : AxisZ}
    (h : Pieces v N r W C (u,(y:ℝ)) Y f j L R i k s t)
    (hS : Scale v r W b K C₀ X₀) (hs : SeenFrom u y X₀ Y)
    (hi : |(i:ℝ)-y| ≤ K*W) (hk : |(k:ℝ)-y| ≤ K*W)
    (hm : Maximum (whole N Y) (price f j) ↑m')
    (hG : m' ≤ (s + L.centered v) + (t + R.centered v) + v*N + G)
    (hC : C₀ ≤ C) (hGC : G + C₀*b ≤ C*b) :
    ∃ M, Bridge v N r b W C (u,(y:ℝ)) Y f j L M R i k := by
  have hw := mul_le_mul_of_nonneg_right hC hS.width
  have hb := mul_le_mul_of_nonneg_right hC hS.price
  obtain ⟨M,hM,hMc⟩ := hS.middle hs hi hk
  have hg := hM.gain
  refine ⟨M,⟨h.left.path,h.left.finish⟩,⟨hM.path,hM.start,hM.finish⟩,
    ⟨h.right.path,h.right.start⟩,⟨s,t,m',h.startPrice,h.endPrice,hm,by linarith⟩,h.low,
    fun c hc => (hMc c hc).trans hw,h.high,fun q hq => (hS.gain hs hi hk hq).trans hb,?_⟩
  intro c hc x hx
  obtain ⟨⟨p,p1,p2,p3⟩,⟨q,q1,q2,q3⟩⟩ := hS.links hs hi hk c hc x hx
  exact ⟨⟨p,p1,fun d hd => (p2 d hd).trans hw,p3.trans hb⟩,
    ⟨q,q1,fun d hd => (q2 d hd).trans hw,q3.trans hb⟩⟩

end TetrominoDeposition.Exchange
