/- Le Chen. The two repaired stretches preserve both required meeting intervals. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Repair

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

lemma repair_left :
    ∃ p : Leg sl.axis (west r) (lo r h) ((ql m.j).site (west r)) (m.leftHalf.site (lo r h)),
      cost v p.path ≤ cost v m.leftHalf + (2*g.η+g.η₀)*S.B r ∧
      ∀ u, IsLayer none u → time u ∈ Icc (-(3*r/8)) (-(3*r/8)+r/16) →
        p.path.site u = z.left.site u := by
  have hr := P.size.r_pos
  have h₁ : west r ≤ aL r := Interior.cyl_before (by linarith)
  have h₂ : aL r ≤ lo r h := Interior.cyl_before (by linarith [P.small_h])
  have hp := m.agree_left m.west_on.1 m.aL_on.1 le_rfl h₂ h₁
  obtain ⟨p,cp⟩ := P.replace hp (m.left_time m.west_on) (m.left_time m.aL_on)
    (show 1/16*r ≤ -(7*r/16) - -(r/2) by linarith)
    (m.near_left m.west_on) (m.near_left m.aL_on)
    (P.inner.middle.site m.j m.west_on.1 (m.left_time m.west_on))
    (m.near_left m.aL_on) m.west_error
    (by simpa using (mul_pos (E.d_pos c.K_one le_rfl g.pos) P.hW).le)
  let q : Leg sl.axis (aL r) (lo r h) (m.leftHalf.site (aL r)) (m.leftHalf.site (lo r h)) :=
    ⟨_,m.agree_left m.aL_on.1 m.lo_on.1 h₁ le_rfl h₂⟩
  refine ⟨p.thenPath q,?_,?_⟩
  · rw [Leg.price]
    have he := between_cost m.leftHalf_spec.1.1 m.west_on m.aL_on m.lo_on h₁ h₂ v
    change _ + cost v (m.leftHalf.restrict (aL r) (lo r h)) ≤ _
    linarith only [cp,he,m.left_short]
  intro u hu ht
  have hl : aL r ≤ u := (earlier (a := aL r) (b := u) (show -(7*r/16) < time u by linarith [ht.1])).le
  have hh : u ≤ lo r h := (earlier (a := u) (b := lo r h) (show time u < -(h*r) by linarith [ht.2,P.small_h])).le
  rw [Leg.right _ _ hl]
  exact (site_piece m.leftHalf_spec.1.1.2.2.2.1 ⟨hl,hh⟩).trans
    (m.left_site ⟨hu,m.aL_on.2.1.trans hl,hh.trans m.lo_on.2.2⟩)

lemma repair_right :
    ∃ p : Leg sl.axis (hi r h) (east r) (m.leftHalf.site (lo r h)) ((ql true).site (east r)),
      cost v p.path ≤ cost v m.rightHalf + (3*g.η+g.η₀)*S.B r ∧
      ∀ u, IsLayer none u → time u ∈ Icc (r/4) (r/4+r/16) →
        p.path.site u = z.right.site u := by
  have hr := P.size.r_pos
  have h₁ : hi r h ≤ postJoin r :=
    (earlier (a := hi r h) (b := postJoin r) (show h*r < r/8 by linarith [P.small_h])).le
  have h₂ : postJoin r ≤ aR r := Interior.cyl_before (by linarith)
  have h₃ : aR r ≤ east r := Interior.cyl_before (by linarith)
  have hδ := (mul_pos (E.d_pos c.K_one le_rfl g.pos) P.hW).le
  have hmove := mul_le_mul_of_nonneg_right
    (show 3*g.η₀ ≤ E.d c.K 1 g.η by linarith [P.move,g.pos₀]) P.hW.le
  have hp := m.agree_right m.hi_on.1 m.post_on.1 le_rfl (h₂.trans h₃) h₁
  obtain ⟨p,cp⟩ := P.replace hp (m.right_time m.hi_on) (m.right_time m.post_on)
    (show 1/16*r ≤ r/8-h*r by linarith [P.small_h])
    (m.near_right m.hi_on) (m.near_right m.post_on)
    (m.near_left m.lo_on) (m.near_right m.post_on)
    (m.hole_error.trans hmove) (by simpa using hδ)
  let q : Leg sl.axis (postJoin r) (aR r) (m.rightHalf.site (postJoin r))
      (m.rightHalf.site (aR r)) :=
    ⟨_,m.agree_right m.post_on.1 m.aR_on.1 h₁ h₃ h₂⟩
  have hu := m.agree_right m.aR_on.1 m.east_on.1 (h₁.trans h₂) le_rfl h₃
  obtain ⟨u,cu⟩ := P.replace hu (m.right_time m.aR_on) (m.right_time m.east_on)
    (show 1/16*r ≤ r/2-7*r/16 by linarith)
    (m.near_right m.aR_on) (m.near_right m.east_on)
    (m.near_right m.aR_on) (P.inner.middle.site true m.east_on.1 (m.right_time m.east_on))
    (by simpa using hδ) m.east_error
  refine ⟨(p.thenPath q).thenPath u,?_,?_⟩
  · rw [Leg.price,Leg.price]
    have he := between_cost m.rightHalf_spec.1.1 m.hi_on m.post_on m.east_on
      h₁ (h₂.trans h₃) v
    have he' := between_cost m.rightHalf_spec.1.1 m.post_on m.aR_on m.east_on h₂ h₃ v
    change _ + cost v (m.rightHalf.restrict (postJoin r) (aR r)) + _ ≤ _
    linarith only [cp,cu,he,he',m.right_short]
  intro b hb ht
  have hl : postJoin r ≤ b := (earlier (a := postJoin r) (b := b) (show r/8 < time b by linarith [ht.1])).le
  have hh : b ≤ aR r := (earlier (a := b) (b := aR r) (show time b < 7*r/16 by linarith [ht.2])).le
  rw [Leg.left _ _ hh,Leg.right _ _ hl]
  exact (site_piece m.rightHalf_spec.1.1.2.2.2.1 ⟨hl,hh⟩).trans
    (m.right_site ⟨hb,m.post_on.2.1.trans hl,hh.trans m.aR_on.2.2⟩)

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
