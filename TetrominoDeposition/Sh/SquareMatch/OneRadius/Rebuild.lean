/- Le Chen. Reconstructing a single ordinary inner path with both agreements and the
class penalty. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Extend

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl}

namespace Passage
variable (m : Passage P z J)
include m

def adjusted := z.value v - classCost sk v J + (∑ i, σ i)*S.B r + a.ζ*S.B r - m.penalty*S.B r

structure Result (m : Passage P z J) (p : History) : Prop where
  slack : Full sl m.j p m.adjusted
  west : ∀ u, IsLayer none u → time u ∈ Icc (-(3*r/8)) (-(3*r/8)+r/16) →
    p.site u = z.left.site u
  east : ∀ u, IsLayer none u → time u ∈ Icc (r/4) (r/4+r/16) → p.site u = z.right.site u
  lo : p.site (Join.lo r h) = m.leftHalf.site (Join.lo r h)
  close : |(p.site (after 0) : ℝ) - m.leftHalf.site (Join.lo r h)| ≤ g.η*S.W r

lemma price (p : Leg sl.axis (west r) (east r)
    ((ql m.j).site (west r)) ((ql true).site (east r)))
    (hc : cost v p.path ≤ cost v m.leftHalf + cost v m.rightHalf + (6*g.η+2*g.η₀)*S.B r) :
    inPrice sl v ql bl m.j (west r) + outPrice v ql (east r) + cost v p.path ≤ m.adjusted := by
  have hin : inPrice sl v ql bl m.j (west r) = m.incoming*S.B r := by
    unfold inPrice incoming leadAt west
    rw [div_mul_cancel₀ _ P.size.B_pos.ne']
  have hout : outPrice v ql (east r) = m.outgoing*S.B r := by
    unfold outPrice outgoing aft east
    rw [div_mul_cancel₀ _ P.size.B_pos.ne']
  have he := mul_le_mul_of_nonneg_right
    (show 8*g.η+5*g.η₀+2*a.τ ≤ 5*g.ε by linarith [g.seven,P.tight,a.slack,g.posε])
    P.size.B_pos.le
  rw [hin,hout]
  unfold adjusted Match.Radii.Wide.Fine.Last.ζ
  linarith only [he,m.middle_upper,hc,m.run.bonus,P.bonus]

lemma rebuild : ∃ p, m.Result p := by
  obtain ⟨p,hp,ep⟩ := m.repair_left
  obtain ⟨q,hq,eq⟩ := m.repair_right
  have h₁ := m.near_left m.lo_on
  obtain ⟨u,hu,cu,eu⟩ := P.inner.pass.middle.returns _ h₁ (lo r h) (hi r h)
    m.lo_on.1 m.hi_on.1 rfl rfl
  let d : Leg sl.axis (lo r h) (hi r h) (m.leftHalf.site (lo r h))
      (m.leftHalf.site (lo r h)) := ⟨u,hu⟩
  let w := (p.thenPath d).thenPath q
  have hv : cost v w.path ≤ cost v m.leftHalf + cost v m.rightHalf + (6*g.η+2*g.η₀)*S.B r := by
    unfold w
    rw [Leg.price,Leg.price]
    have hd : cost v d.path ≤ g.η*S.B r := (abs_le.mp cu).2
    linarith only [hp,hq,hd]
  obtain ⟨f',hf,ef⟩ := P.inner.middle.attach m.j m.west_on.1 m.east_on.1
    (m.left_time m.west_on) (m.right_time m.east_on) w
  have hw₁ : west r ≤ lo r h := Interior.cyl_before (by linarith [P.size.r_pos,P.small_h])
  have hw₂ : hi r h ≤ east r :=
    (earlier (a := hi r h) (b := east r) (show h*r < r/2 by linarith [P.size.r_pos,P.small_h])).le
  have hl : lo r h ≤ after 0 :=
    (earlier (a := lo r h) (b := after 0) (neg_neg_of_pos P.hr)).le
  have hh : after 0 ≤ hi r h := Interior.cyl_after P.hr.le
  have hz (a) (ha : a ∈ Icc (lo r h) (hi r h)) : f'.site a = u.site a := by
    rw [ef _ ⟨hw₁.trans ha.1,ha.2.trans hw₂⟩]
    exact (Leg.left _ _ ha.2).trans (Leg.right _ _ ha.1)
  refine ⟨f',hf.weaken (m.price w hv),?_,?_,(hz _ ⟨le_rfl,hl.trans hh⟩).trans d.start,?_⟩
  · intro b hb ht
    have hb₁ : west r ≤ b := (earlier (a := west r) (b := b)
      (show -(r/2) < time b by linarith [ht.1,P.size.r_pos])).le
    have hb₂ : b ≤ lo r h := (earlier (a := b) (b := lo r h)
      (show time b < -(h*r) by linarith [ht.2,P.small_h,P.size.r_pos])).le
    rw [ef _ ⟨hb₁,hb₂.trans ((hl.trans hh).trans hw₂)⟩]
    exact (Leg.left _ _ (hb₂.trans (hl.trans hh))).trans ((Leg.left _ _ hb₂).trans (ep b hb ht))
  · intro b hb ht
    have hb₁ : hi r h ≤ b := (earlier (a := hi r h) (b := b)
      (show h*r < time b by linarith [ht.1,P.size.r_pos,P.small_h])).le
    have hb₂ : b ≤ east r := (earlier (a := b) (b := east r)
      (show time b < r/2 by linarith [ht.2,P.size.r_pos])).le
    rw [ef _ ⟨hw₁.trans ((hl.trans hh).trans hb₁),hb₂⟩]
    exact (Leg.right _ _ hb₁).trans (eq b hb ht)
  rw [hz _ ⟨hl,hh⟩]
  exact eu _ (d.active (after_layer _ _) hl hh)

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
