/- Le Chen. Distances at the faces, at intermediate sites and before the shift. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Optional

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

lemma faces {p : History} (hp : m.Result p)
    (ht : sl.Tame J (ξ'*S.B r) (8*r) (c.D₀*S.W r) p) :
    nearSite (f.w*S.W r) (z.left.site (lo r h)) ∧
    nearSite (f.w*S.W r) (z.right.site (hi r h)) := by
  have O := P.inner.small
  have ht' : sl.Tame J (ξ'*S.B r) (8*r) (c.D₀*S.W r) (ql J) := by
    refine ⟨_,O.wit.runs J,?_,fun d hd hv => (O.wit.range J d hd hv).trans
      (mul_le_mul_of_nonneg_right O.radii.1 P.hW.le)⟩
    have h := a.arrays P.order
    have hτ : a.τ ≤ ξ' := by linarith [h.1,h.2.1,a.posτ]
    linarith only [O.wit.slack J,mul_le_mul_of_nonneg_right hτ P.size.B_pos.le]
  have h₀ := at_zero P.size.r_pos
  obtain ⟨_,hr,hr'⟩ := ht
  have hd := (O.orig.meets J p (ql J)).2 ⟨_,hr,hr'⟩ ht' _
    (on_box (s := sl) hr.1 O.orig.room.1 O.orig.room.2.1 (after_layer _ _) h₀)
    (O.onBox J (after_layer _ _) h₀) rfl
  have h₁ : g.η+3*g.η₀+f.w/5 ≤ f.w := by linarith [g.window,g.seven,P.tight,g.posε]
  have hw := mul_le_mul_of_nonneg_right h₁ P.hW.le
  rw [← m.left_site m.lo_on,← m.right_site m.hi_on]
  obtain ⟨h₂,h₃⟩ := abs_le.mp (O.wit.cut J)
  obtain ⟨h₄,h₅⟩ := abs_le.mp hd
  obtain ⟨h₆,h₇⟩ := abs_le.mp hp.close
  obtain ⟨h₈,h₉⟩ := abs_le.mp m.hole_error
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hw,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,P.size.window,P.shift]

lemma west_inside {d : Layer} (hd : IsLayer none d) (hl : lo r h ≤ d) (hu : d ≤ after 0) :
    |(z.left.site d : ℝ)| < D/2*S.W r := by
  have he : -(h*r) ≤ time d := time_mono hl
  have hn := m.left_on hd (by linarith [P.small_h,P.size.r_pos]) (time_mono hu)
  rw [← m.left_site hn]
  exact lt_of_le_of_lt (m.controlled.1.1 d hn (m.left_time hn))
    (mul_lt_mul_of_pos_right (by linarith [P.room_left]) P.hW)

lemma east_inside {d : Layer} (hd : IsLayer none d) (hl : after 0 ≤ d) (hu : d ≤ hi r h) :
    |(z.right.site d : ℝ)| < D/2*S.W r := by
  have he : time d ≤ h*r := time_mono hu
  have hn : m.rightHalf.On none d := ⟨hd,hl,
    (earlier (a := d) (b := east r) (show time d < r/2 by
      linarith [P.small_h,P.size.r_pos])).le.trans m.east_le⟩
  rw [← m.right_site hn]
  exact lt_of_le_of_lt (m.controlled.2.1 d hn (m.right_time hn))
    (mul_lt_mul_of_pos_right (by linarith [P.room_left]) P.hW)

lemma shift_inside {i : ℤ} (hi : |(i : ℝ) - z.left.finish| ≤ 1) :
    |(i : ℝ)| < D/2*S.W r := by
  have h := m.controlled.1.1 _ (on_last m.leftHalf_spec.1.1) (at_zero P.size.r_pos)
  change |(m.leftHalf.finish : ℝ)| ≤ _ at h
  rw [m.leftHalf_spec.2.2] at h
  have he := mul_lt_mul_of_pos_right (show c.L₀+1 < D/2 by linarith [P.room_left]) P.hW
  linarith only [h,he,P.size.one,hi,abs_sub_abs_le_abs_sub (i:ℝ) z.left.finish]

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
