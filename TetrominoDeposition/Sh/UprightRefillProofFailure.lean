/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. An open missed interval or a separated layer
persists in the translated cylinder. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofEvidence
public import TetrominoDeposition.Sh.UprightRefillProofPiece
public import TetrominoDeposition.Sh.UprightRefillProofRetained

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
open ExteriorPrice (AtFaces Kept Bad cylinder_piece)

def reflects (Q : Box) (q p : History) : Prop :=
  (∀ c, IsLayer none c → time c ∈ Icc (Q.b.1-6*Q.r) (Q.b.1-6*Q.r+12*Q.r) →
    p.On none c) ∧
  ∀ c, p.On none c → p.site c = q.site (moveLayer (-(Q.d.H:ℝ)) c)

lemma piece {Q : Box} {σ : ℝ} {g : ℤ → ℤ → WithBot ℝ}
    (hx : Sees Q.d.H 0 m X) (hm : good m) (hf : FiniteSearch X)
    (hr : Count.Room Q.d.H (6*Q.r) (whereAt Q)) (hW : 0 < Q.W)
    (hg : AtFaces Q.d.H (Q.b.1-6*Q.r) (12*Q.r) X (rewards Q.d.list) J g)
    (hq : Q.d.near m J (σ*Q.B) q)
    (hc : confined Q.d q Q.b.1 (6*Q.r) Q.b.2 ((Q.D-1)*Q.W)) :
    ∃ p, Kept (Q.b.1-6*Q.r) (12*Q.r) Q.b.2 (Q.D*Q.W) ((Q.D-1)*Q.W) (σ*Q.B)
      (pairPrice g) X p ∧ reflects Q q p := by
  have h₁ : 0 ≤ Q.b.1-3*Q.r-8*(6*Q.r) := hr.low
  have h₂ : Q.b.1-3*Q.r+8*(6*Q.r) ≤ Q.d.H := hr.high
  have hu : 0 < 6*Q.r := hr.pos
  have hs : StaysIn (Q.b.1-6*Q.r) (12*Q.r) Q.b.2 ((Q.D-1)*Q.W) (toSlab Q.d.H q) := by
    intro c hl ht
    rw [at_site]
    refine hc _ ⟨moveLayer_isLayer hl.1,?_⟩
    rw [age,time_move,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨p,hp,h₃,h₄⟩ := cylinder_piece (V := Q.D*Q.W) (cutting X) hf (by linarith)
    (by linarith) (by linarith) hg (by linarith) (near hx hm hq) hs
  exact ⟨p,hp,h₃,fun c h => (h₄ c h).2.2.trans at_site⟩

lemma detects {Q : Box} {σ w : ℝ} {g : Bool → ℤ → ℤ → WithBot ℝ}
    (hx : Sees Q.d.H 0 m X) (hm : good m) (hf : FiniteSearch X)
    (hr : Count.Room Q.d.H (6*Q.r) (whereAt Q)) (hW : 0 < Q.W)
    (hg : ∀ J, AtFaces Q.d.H (Q.b.1-6*Q.r) (12*Q.r) X (rewards Q.d.list) J (g J))
    (h : Q.Fails m σ w) :
    ∃ J, Bad (Q.b.1-6*Q.r) (12*Q.r) Q.b.2 (Q.D*Q.W) ((Q.D-1)*Q.W) (σ*Q.B)
      (w*Q.W) (Q.r/100) (pairPrice (g J)) X := by
  obtain ⟨J,f,f',h₁,h₂,c₁,c₂,hbad⟩ := h
  obtain ⟨p,hp,hp'⟩ := piece hx hm hf hr hW (hg J) h₁ c₁
  obtain ⟨q,hq,hq'⟩ := piece hx hm hf hr hW (hg J) h₂ c₂
  refine ⟨J,p,q,hp,hq,fun hpass => hbad ⟨?_,?_⟩⟩
  · intro c hc
    have ht := abs_le.mp hc.2
    let x := moveLayer Q.d.H c
    have ht' : time x ∈ Icc (Q.b.1-6*Q.r) (Q.b.1-6*Q.r+12*Q.r) := by
      rw [show time x = age Q.d c from rfl]
      constructor <;> linarith [hr.pos]
    have ha := hp'.1 x (moveLayer_isLayer hc.1) ht'
    have hb := hq'.1 x (moveLayer_isLayer hc.1) ht'
    have hn := hpass.1 x ha hb
    rwa [hp'.2 _ ha,hq'.2 _ hb,show moveLayer (-(Q.d.H:ℝ)) x = c from moveLayer_neg] at hn
  intro z hz hz'
  obtain ⟨x,ht,ha,hb,he⟩ := hpass.2 z (z+Q.r/100) (by linarith [hr.pos])
    (by linarith [hr.pos]) (by linarith)
  refine ⟨moveLayer (-(Q.d.H:ℝ)) x,moveLayer_isLayer ha.1,?_,?_⟩
  · rwa [age,time_move,neg_add_cancel_right]
  · rwa [hp'.2 x ha,hq'.2 x hb] at he

end TetrominoDeposition.Sh.Upright.Refill.Slab
