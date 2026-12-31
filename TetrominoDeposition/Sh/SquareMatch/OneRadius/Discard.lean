/- Le Chen. The four discarded costs and the price retained in the two ordinary
stretches. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Trim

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

lemma west_short :
    -(g.η₀*S.B r) ≤ head v m.leftHalf (west r) ∧
    |(m.leftHalf.site (west r) : ℝ) - z.position (after (m.y 1))| ≤ g.η₀*S.W r := by
  have hp := m.leftHalf_spec
  have ha := on_first hp.1.1
  have hb := m.west_on
  have he := section_of hp.1.1 ha hb hb.2.1
  have hprice := (P.passes.joins.paths _ he.1.1 (m.yin 1) (m.left_time hb)
    (.inl (by rw [he.2.1,site_initial hp.1.1,hp.2.1]; exact m.ybound 1))).2.1 m.west_time
  have hu := ((m.controlled.1.2 _ _ ha hb hb.2.1 (m.yin 1) (m.left_time hb)).2 m.west_time)
  rw [site_initial hp.1.1,hp.2.1] at hu
  exact ⟨hprice,hu⟩

lemma east_short :
    -(g.η₀*S.B r) ≤ tail v m.rightHalf (east r) ∧
    |(m.rightHalf.site (east r) : ℝ) - z.position (before (m.x 2))| ≤ g.η₀*S.W r := by
  have hp := m.rightHalf_spec
  have ha := m.east_on
  have hb := on_last hp.1.1
  have he := section_of hp.1.1 ha hb ha.2.2
  have hprice := (P.passes.joins.paths _ he.1.1 (m.right_time ha) (m.xin 2)
    (.inr (by rw [he.2.2,← History.finish,hp.2.2]; exact m.xbound 2))).2.1 m.east_time
  have hu := ((m.controlled.2.2 _ _ ha hb ha.2.2 (m.right_time ha) (m.xin 2)).2 m.east_time)
  rw [← History.finish,hp.2.2,abs_sub_comm] at hu
  exact ⟨hprice,hu⟩

lemma lo_short :
    -(g.η*S.B r) ≤ tail v m.leftHalf (lo r h) ∧
    |(z.left.finish : ℝ) - m.leftHalf.site (lo r h)| ≤ g.η₀*S.W r := by
  have hp := m.leftHalf_spec
  have ha := m.lo_on
  have hb := on_last hp.1.1
  have he := section_of hp.1.1 ha hb ha.2.2
  have hn := at_zero P.size.r_pos
  have h₀ := mul_le_mul_of_nonneg_right g.h_η₀ P.size.r_pos.le
  have h₁ := mul_le_mul_of_nonneg_right g.h_η P.size.r_pos.le
  have hh := mul_le_mul_of_nonneg_right P.short P.size.r_pos.le
  have hprice := (P.passes.middle.paths _ he.1.1 (m.left_time ha) hn
    (.inl (m.near_left ha))).2.1 (show 0 - -(h*r) ≤ _ by linarith [P.hr])
  have hu := ((m.controlled.1.2 _ _ ha hb ha.2.2 (m.left_time ha) hn).2
    (show 0 - -(h*r) ≤ _ by linarith [P.hr]))
  rw [← History.finish,hp.2.2] at hu
  exact ⟨hprice,hu⟩

lemma hi_short :
    -(g.η*S.B r) ≤ head v m.rightHalf (hi r h) ∧
    |(m.rightHalf.site (hi r h) : ℝ) - z.right.start| ≤ g.η₀*S.W r := by
  have hp := m.rightHalf_spec
  have ha := on_first hp.1.1
  have hb := m.hi_on
  have he := section_of hp.1.1 ha hb hb.2.1
  have hn := at_zero P.size.r_pos
  have h₀ := mul_le_mul_of_nonneg_right g.h_η₀ P.size.r_pos.le
  have h₁ := mul_le_mul_of_nonneg_right g.h_η P.size.r_pos.le
  have hh := mul_le_mul_of_nonneg_right P.short P.size.r_pos.le
  have hprice := (P.passes.middle.paths _ he.1.1 hn (m.right_time hb)
    (.inr (by rw [he.2.2]; exact m.near_right hb))).2.1 (show h*r - 0 ≤ _ by linarith [P.hr])
  have hu := ((m.controlled.2.2 _ _ ha hb hb.2.1 hn (m.right_time hb)).2
    (show h*r - 0 ≤ _ by linarith [P.hr]))
  rw [site_initial hp.1.1,hp.2.1] at hu
  exact ⟨hprice,hu⟩

lemma left_short :
    cost v (m.leftHalf.restrict (west r) (lo r h)) ≤ cost v m.leftHalf + (g.η+g.η₀)*S.B r := by
  have he : west r ≤ lo r h := Interior.cyl_before (by linarith [P.size.r_pos,P.small_h])
  have ht := tail_split m.leftHalf_spec.1.1 m.west_on m.lo_on he v
  linarith only [ht,m.west_short.1,m.lo_short.1,full_cost m.leftHalf_spec.1.1 v (west r)]

lemma right_short :
    cost v (m.rightHalf.restrict (hi r h) (east r)) ≤ cost v m.rightHalf + (g.η+g.η₀)*S.B r := by
  have he : hi r h ≤ east r := (earlier (show time (hi r h) < time (east r)
    from (show h*r < r/2 by linarith [P.size.r_pos,P.small_h]))).le
  have ht := tail_split m.rightHalf_spec.1.1 m.hi_on m.east_on he v
  linarith only [ht,m.hi_short.1,m.east_short.1,full_cost m.rightHalf_spec.1.1 v (hi r h)]

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
