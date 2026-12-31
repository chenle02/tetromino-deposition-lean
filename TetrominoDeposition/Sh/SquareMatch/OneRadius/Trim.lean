/- Le Chen. The four layers where the central path is shortened. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Inside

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

lemma west_le : after (m.y 1) ≤ west r := by
  have hh : m.y 1 < -r+1/2*r := (m.parts.end_mem 1).2
  exact (earlier (a := after (m.y 1)) (b := west r)
    (show m.y 1 < -(r/2) by linarith)).le

lemma east_le : east r ≤ before (m.x 2) :=
  Interior.cyl_before (show r/2 < m.x 2 from (m.parts.begin_mem 2).1).le

lemma west_time : -(r/2) - m.y 1 ≤ E.d c.K₀ c.A₀ g.η₀*r := by
  have ht : -r+(1/2-a.e)*r ≤ m.y 1 := (m.trace 1).stop
  linarith [mul_le_mul_of_nonneg_right a.short P.size.r_pos.le,
    mul_pos a.pose P.size.r_pos]

lemma east_time : m.x 2 - r/2 ≤ E.d c.K₀ c.A₀ g.η₀*r := by
  have ht : m.x 2 ≤ r/2+a.e*r := (m.trace 2).start
  linarith [mul_le_mul_of_nonneg_right a.short P.size.r_pos.le,
    mul_pos a.pose P.size.r_pos]

lemma left_on {u : Layer} (hu : IsLayer none u) (h₁ : -(r/2) ≤ time u)
    (h₂ : time u ≤ 0) : m.leftHalf.On none u :=
  ⟨hu,m.west_le.trans (Prod.Lex.toLex_mono ⟨h₁,bot_le⟩),Prod.Lex.toLex_mono ⟨h₂,le_top⟩⟩

lemma right_on {u : Layer} (hu : IsLayer none u) (h₁ : 0 < time u)
    (h₂ : time u < r/2) : m.rightHalf.On none u :=
  ⟨hu,Walk.flip h₁,(earlier (a := u) (b := east r) h₂).le.trans m.east_le⟩

lemma left_site {u : Layer} (hu : m.leftHalf.On none u) :
    m.leftHalf.site u = z.left.site u :=
  site_piece m.run.left.1.2.2.2.1 hu.2

lemma right_site {u : Layer} (hu : m.rightHalf.On none u) :
    m.rightHalf.site u = z.right.site u :=
  site_piece m.run.right.1.2.2.2.1 hu.2

lemma left_time {u : Layer} (hu : m.leftHalf.On none u) : nearTime (8*r) u := by
  have h₁ : m.y 1 ≤ time u := time_mono hu.2.1
  have h₂ : time u ≤ 0 := time_mono hu.2.2
  exact abs_le.mpr ⟨(abs_le.mp (m.yin 1)).1.trans h₁,by linarith [P.size.r_pos]⟩

lemma right_time {u : Layer} (hu : m.rightHalf.On none u) : nearTime (8*r) u := by
  have h₁ : 0 ≤ time u := time_mono hu.2.1
  have h₂ : time u ≤ m.x 2 := time_mono hu.2.2
  exact abs_le.mpr ⟨by linarith [P.size.r_pos],h₂.trans (abs_le.mp (m.xin 2)).2⟩

lemma near_left {u : Layer} (hu : m.leftHalf.On none u) :
    nearSite (c.K*S.W r) (m.leftHalf.site u) :=
  le_trans (m.controlled.1.1 _ hu (m.left_time hu)) (mul_le_mul_of_nonneg_right c.middle P.hW.le)

lemma near_right {u : Layer} (hu : m.rightHalf.On none u) :
    nearSite (c.K*S.W r) (m.rightHalf.site u) :=
  le_trans (m.controlled.2.1 _ hu (m.right_time hu)) (mul_le_mul_of_nonneg_right c.middle P.hW.le)

lemma west_on : m.leftHalf.On none (west r) :=
  m.left_on (before_layer _ _) le_rfl (neg_nonpos.mpr (half_pos P.size.r_pos).le)

lemma east_on : m.rightHalf.On none (east r) :=
  ⟨before_layer _ _,Walk.flip (a := east r) (half_pos P.size.r_pos),m.east_le⟩

lemma lo_on : m.leftHalf.On none (lo r h) :=
  m.left_on (before_layer _ _) (show -(r/2) ≤ -(h*r) by linarith [P.small_h,P.size.r_pos])
    (neg_nonpos.mpr P.hr.le)

lemma hi_on : m.rightHalf.On none (hi r h) :=
  m.right_on (after_layer _ _) P.hr (show h*r < r/2 by linarith [P.small_h,P.size.r_pos])

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
