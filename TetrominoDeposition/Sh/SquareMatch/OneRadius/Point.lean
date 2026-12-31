/- Le Chen. The two tolerances for paths through a prescribed site. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Capture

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

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma layer_order : west r ≤ lo r h ∧ lo r h ≤ after 0 ∧ after 0 ≤ hi r h ∧ hi r h ≤ east r :=
  ⟨Interior.cyl_before (by linarith [P.size.r_pos,P.small_h]),
    (earlier (a := lo r h) (b := after 0) (neg_neg_of_pos P.hr)).le,
    Interior.cyl_after P.hr.le,
    (earlier (a := hi r h) (b := east r) (show h*r < r/2 by linarith [P.size.r_pos,P.small_h])).le⟩

lemma layers : nearTime (8*r) (west r) ∧ nearTime (8*r) (lo r h) ∧
    nearTime (8*r) (hi r h) ∧ nearTime (8*r) (east r) := by
  obtain ⟨l,m,n,k⟩ := P.layer_order
  have h₁ := (m.trans n).trans k
  have h₂ := l.trans h₁
  exact ⟨box_band le_rfl h₂,box_band l h₁,box_band (l.trans (m.trans n)) k,box_band h₂ le_rfl⟩

end Stage

structure Point (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
    (η : ℝ) (i : ℤ) : Prop where
  old : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K (E.bound c.K 1) (E.d c.K 1 η) η sl ql bl
  test : Triple E S v r h R c.K 1 η sl.axis
  changed : Triple E S v r h R c.K 1 η X
  small : η ≤ 1
  short : h ≤ E.d c.K 1 η
  room : 8 ≤ E.d c.K 1 η*S.W r
  move : 4*g.η' ≤ E.d c.K 1 η
  site : |(i:ℝ)| ≤ E.d c.K 1 η/4*S.W r

variable {η : ℝ} {i : ℤ}

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma center : Point P g.η 0 := by
  refine ⟨P.inner.middle,P.inner.pass.middle,P.passes.middle,
    by linarith [g.small,g.seven,P.order,P.one],by linarith [P.short,g.h_η,g.posh],
    P.size.middle,g.move,?_⟩
  simp only [Int.cast_zero,abs_zero]
  linarith [P.size.middle]

lemma point (hn : nearSite (f.w*S.W r) i) : Point P f.ηc i :=
  ⟨P.inner.window,P.inner.pass.window,P.passes.window,by linarith [f.errors,P.one],
    P.short.trans g.h_ηc,P.size.through,g.movec,
    le_trans hn (mul_le_mul_of_nonneg_right (by linarith [f.near]) P.hW.le)⟩

end Stage

namespace Point
variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl}
variable (U : Point P η i)
include U

lemma near : nearSite (c.K*S.W r) i :=
  U.site.trans (mul_le_mul_of_nonneg_right
    (by linarith [E.d_quarter c.K 1 η,c.K_one]) P.hW.le)

lemma close (J : Bool) {d : Layer} (hd : IsLayer none d) (ht : nearTime (8*r) d)
    (he : |time d| ≤ h*r) : |((ql J).site d:ℝ)-i| ≤ E.d c.K 1 η*S.W r := by
  have O := P.inner.motion
  have ha := O.onBox J hd ht
  have hb := O.onBox J (after_layer _ _) (at_zero P.size.r_pos)
  have h₀ : h*r ≤ E.d c.K 1 g.η'*r :=
    mul_le_mul_of_nonneg_right (P.short.trans g.h_η') P.size.r_pos.le
  have hh : |((ql J).site d:ℝ)-(ql J).site (after 0)| ≤ g.η'*S.W r := by
    rcases le_total d (after 0) with hl|hl
    · rw [abs_sub_comm]
      exact ((O.controlled J).2 _ _ ha hb hl ht (at_zero P.size.r_pos)).2
        (show 0 - time d ≤ _ by linarith [(abs_le.mp he).1])
    exact ((O.controlled J).2 _ _ hb ha hl (at_zero P.size.r_pos) ht).2
      (show time d - 0 ≤ _ by linarith [(abs_le.mp he).2])
  apply (abs_sub _ _).trans
  linarith only [hh,abs_sub_abs_le_abs_sub ((ql J).site d : ℝ) ((ql J).site (after 0)),
    O.wit.cut J,U.site,U.room,mul_le_mul_of_nonneg_right U.move P.hW.le]

end Point

end TetrominoDeposition.Sh.SquareMatch.Join
