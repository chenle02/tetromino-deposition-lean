/- Le Chen. Least-cost replacements for prescribed sites just outside the hole. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Discard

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

lemma agree_left {u u' : Layer} (hu : IsLayer none u) (hu' : IsLayer none u')
    (h₁ : west r ≤ u) (h₂ : u' ≤ lo r h) (h₃ : u ≤ u') :
    Endpoints sl.axis none u u' (m.leftHalf.site u) (m.leftHalf.site u')
      (m.leftHalf.restrict u u') := by
  have hl := m.west_le.trans h₁
  have hr := h₂.trans m.lo_on.2.2
  exact P.inner_orig m.leftHalf_spec.1.1 ⟨hu,hl,h₃.trans hr⟩ ⟨hu',hl.trans h₃,hr⟩ h₃
    (.inl ⟨h₁,h₂⟩) m.controlled.1

lemma agree_right {u u' : Layer} (hu : IsLayer none u) (hu' : IsLayer none u')
    (h₁ : hi r h ≤ u) (h₂ : u' ≤ east r) (h₃ : u ≤ u') :
    Endpoints sl.axis none u u' (m.rightHalf.site u) (m.rightHalf.site u')
      (m.rightHalf.restrict u u') := by
  have hl := m.hi_on.2.1.trans h₁
  have hr := h₂.trans m.east_le
  exact P.inner_orig m.rightHalf_spec.1.1 ⟨hu,hl,h₃.trans hr⟩ ⟨hu',hl.trans h₃,hr⟩ h₃
    (.inr ⟨h₁,h₂⟩) m.controlled.2

lemma west_error :
    |(m.leftHalf.site (west r) : ℝ) - (ql m.j).site (west r)| ≤ E.d c.K 1 g.η*S.W r := by
  have he : |(z.position (after (m.y 1)) : ℝ)/S.W r -
      ((ql m.j).site (west r) : ℝ)/S.W r| ≤ (1+c.Dc)*a.e := (m.trace 1).out
  have ht := abs_le.mp (normalize P.hW he)
  have hd := mul_le_mul_of_nonneg_right a.reach P.hW.le
  have hm := mul_le_mul_of_nonneg_right P.move P.hW.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp m.west_short.2
  exact abs_le.mpr ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩

lemma east_error :
    |(m.rightHalf.site (east r) : ℝ) - (ql true).site (east r)| ≤ E.d c.K 1 g.η*S.W r := by
  have he : |(z.position (before (m.x 2)) : ℝ)/S.W r -
      ((ql true).site (east r) : ℝ)/S.W r| ≤ (1+c.Dc)*a.e := (m.trace 2).inp
  have ht := abs_le.mp (normalize P.hW he)
  have hd := mul_le_mul_of_nonneg_right a.reach P.hW.le
  have hm := mul_le_mul_of_nonneg_right P.move P.hW.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp m.east_short.2
  exact abs_le.mpr ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩

lemma hole_error :
    |(m.rightHalf.site (hi r h) : ℝ) - m.leftHalf.site (lo r h)| ≤ 3*g.η₀*S.W r := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp m.lo_short.2
  obtain ⟨h₃,h₄⟩ := abs_le.mp m.hi_short.2
  obtain ⟨h₅,h₆⟩ := abs_le.mp m.run.dist
  exact abs_le.mpr ⟨by linarith [P.shift],by linarith [P.shift]⟩

lemma aL_on : m.leftHalf.On none (aL r) := by
  exact m.left_on (before_layer _ _) (show -(r/2) ≤ -(7*r/16) by linarith [P.size.r_pos])
    (show -(7*r/16) ≤ 0 by linarith [P.size.r_pos])
lemma aR_on : m.rightHalf.On none (aR r) :=
  m.right_on (before_layer _ _) (show 0 < 7*r/16 by linarith [P.size.r_pos])
    (show 7*r/16 < r/2 by linarith [P.size.r_pos])
lemma post_on : m.rightHalf.On none (postJoin r) :=
  m.right_on (before_layer _ _) (show 0 < r/8 by linarith [P.size.r_pos])
    (show r/8 < r/2 by linarith [P.size.r_pos])

end Passage

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma replace {u u' : Layer} {i i' j j' : ℤ} {p : History}
    (hp : Endpoints sl.axis none u u' i j p)
    (ht : nearTime (8*r) u) (ht' : nearTime (8*r) u') (hgap : 1/16*r ≤ time u' - time u)
    (h₁ : nearSite (c.K*S.W r) i) (h₂ : nearSite (c.K*S.W r) j)
    (h₃ : nearSite (c.K*S.W r) i') (h₄ : nearSite (c.K*S.W r) j')
    (e₁ : |(i:ℝ)-i'| ≤ E.d c.K 1 g.η*S.W r)
    (e₂ : |(j:ℝ)-j'| ≤ E.d c.K 1 g.η*S.W r) :
    ∃ w : Leg sl.axis u u' i' j', cost v w.path ≤ cost v p + g.η*S.B r := by
  have hd := (E.d_pos c.K_one le_rfl g.pos).le
  have ha := hp.1.1.1
  have hb := hp.1.1.2.1
  rw [hp.1.2.1] at ha
  rw [hp.1.2.2] at hb
  obtain ⟨q,hq,e⟩ := bridge P.inner.middle.conn (mul_nonneg hd P.size.r_pos.le)
    ⟨ha,hb,ht,ht',hgap,h₁,h₂⟩ ⟨ha,hb,ht,ht',hgap,h₃,h₄⟩ e₁ e₂ hp
  exact ⟨⟨q,hq⟩,e⟩

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
