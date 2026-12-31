/- Le Chen. Moving the two endpoints with the short discarded pieces charged. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Point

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

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl} {η : ℝ} {i : ℤ}

namespace Point
variable (U : Point P η i)
include U

lemma west_leg (J : Bool) :
    ∃ p : Leg sl.axis (west r) (lo r h) ((ql J).site (west r)) i,
      cost v p.path ≤ head v (ql J) (after 0) - head v (ql J) (west r) + 2*η*S.B r := by
  have O := U.old
  obtain ⟨hw,hl,_⟩ := P.layers
  obtain ⟨lw,lz,_⟩ := P.layer_order
  have h₁ := O.onBox J (before_layer _ _) hw
  have h₂ := O.onBox J (before_layer _ _) hl
  have ht := at_zero P.size.r_pos
  have h₃ := O.onBox J (after_layer _ _) ht
  have e := (O.wit.runs J).1.1
  have hp := section_of e h₁ h₂ lw
  have hq := section_of e h₂ h₃ lz
  have hn := O.site J (before_layer _ _) hw
  have hm := O.site J (before_layer _ _) hl
  have hg : 1/16*r ≤ time (lo r h) - time (west r) := by
    change _ ≤ -(h*r) - -(r/2)
    linarith [P.small_h,P.size.r_pos]
  have he := U.close J h₂.1 hl (by
    change |-(h*r)| ≤ _
    rw [abs_neg,abs_of_pos P.hr])
  obtain ⟨p,hp',hv⟩ := bridge O.conn (mul_nonneg O.pos.2.2.2.1 P.size.r_pos.le)
    ⟨h₁.1,h₂.1,hw,hl,hg,hn,hm⟩ ⟨h₁.1,h₂.1,hw,hl,hg,hn,U.near⟩
    (by rw [sub_self,abs_zero]; linarith [U.room]) he hp
  have hprice := (U.test.paths _ hq.1.1 hl ht (.inl hm)).2.1
    (show 0 - -(h*r) ≤ _ by linarith [mul_le_mul_of_nonneg_right U.short P.size.r_pos.le])
  refine ⟨⟨p,hp'⟩,?_⟩
  change cost v p ≤ _
  unfold west
  rw [head_split e h₂ h₃ lz,head_split e h₁ h₂ lw]
  linarith only [hv,hprice]

lemma east_leg :
    ∃ p : Leg sl.axis (hi r h) (east r) i ((ql true).site (east r)),
      cost v p.path ≤ tail v (ql true) (after 0) - tail v (ql true) (east r) + 2*η*S.B r := by
  have O := U.old
  obtain ⟨_,_,hh,he⟩ := P.layers
  obtain ⟨_,_,zh,le⟩ := P.layer_order
  have ht := at_zero P.size.r_pos
  have h₁ := O.onBox true (after_layer _ _) ht
  have h₂ := O.onBox true (after_layer _ _) hh
  have h₃ := O.onBox true (before_layer _ _) he
  have e := (O.wit.runs true).1.1
  have hp := section_of e h₂ h₃ le
  have hq := section_of e h₁ h₂ zh
  have hn := O.site true (before_layer _ _) he
  have hm := O.site true (after_layer _ _) hh
  have hg : 1/16*r ≤ time (east r) - time (hi r h) := by
    change _ ≤ r/2 - h*r
    linarith [P.small_h,P.size.r_pos]
  have ha := U.close true h₂.1 hh (abs_of_pos P.hr).le
  obtain ⟨p,hp',hv⟩ := bridge O.conn (mul_nonneg O.pos.2.2.2.1 P.size.r_pos.le)
    ⟨h₂.1,h₃.1,hh,he,hg,hm,hn⟩ ⟨h₂.1,h₃.1,hh,he,hg,U.near,hn⟩
    ha (by rw [sub_self,abs_zero]; linarith [U.room]) hp
  have hprice := (U.test.paths _ hq.1.1 ht hh (.inl (O.site true h₁.1 ht))).2.1
    (show h*r - 0 ≤ _ by linarith [mul_le_mul_of_nonneg_right U.short P.size.r_pos.le])
  refine ⟨⟨p,hp'⟩,?_⟩
  change cost v p ≤ _
  unfold east
  rw [tail_split e h₁ h₂ zh,tail_split e h₂ h₃ le]
  linarith only [hv,hprice]

end Point

end TetrominoDeposition.Sh.SquareMatch.Join
