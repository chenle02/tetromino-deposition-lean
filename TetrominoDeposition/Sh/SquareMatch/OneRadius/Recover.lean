/- Le Chen. The price floor and the exclusion of the other class. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Rebuild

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

lemma price_floor (hz : Walk.Runs sk t.axis J z) :
    -a.ζ*S.B r ≤ z.value v - classCost sk v J + (∑ i, σ i)*S.B r := by
  have h := (a.arrays P.order).1
  by_cases hv : z.value v ≤ classCost sk v J - ((∑ i, σ i) - 1)*S.B r
  · obtain ⟨m⟩ := P.pass hz hv
    obtain ⟨p,hp⟩ := m.rebuild
    have hx := hp.slack.nonneg P.inner.small.orig.good
    have hn : 0 ≤ m.penalty := by unfold Passage.penalty; split <;> linarith [f.pos₁,f.apart]
    unfold Passage.adjusted at hx
    linarith only [hx,mul_nonneg hn P.size.B_pos.le]
  linarith only [hv,P.size.B_pos,mul_nonneg h P.size.B_pos.le]

lemma recover {x : ℝ} (hz : Walk.Runs sk t.axis J z)
    (hv : z.value v - classCost sk v J + (∑ i, σ i)*S.B r + a.ζ*S.B r ≤ x*S.B r)
    (hx : x < ξ) :
    ∃ (m : Passage P z J) (p : History), m.Result p ∧
      sl.Tame J (x*S.B r) (8*r) (c.D₀*S.W r) p := by
  have hb := mul_le_mul_of_nonneg_right (hx.le.trans P.one) P.size.B_pos.le
  rw [one_mul] at hb
  obtain ⟨m⟩ := P.pass hz (by
    linarith only [hb,hv,mul_nonneg (a.arrays P.order).1 P.size.B_pos.le])
  obtain ⟨p,hp⟩ := m.rebuild
  have he : m.i = J := by
    by_contra h
    have hn := hp.slack.nonneg P.inner.small.orig.good
    simp only [Passage.adjusted,Passage.penalty,h,ite_false] at hn
    linarith only [hv,hn,mul_lt_mul_of_pos_right hx P.size.B_pos]
  have hf := hp.slack
  rw [← m.common,he] at hf
  have hs : Full sl J p (x*S.B r) := hf.weaken (by
    simpa only [Passage.adjusted,Passage.penalty,he,ite_true,zero_mul,sub_zero] using hv)
  have o := P.inner.small.orig
  refine ⟨m,p,hp,hs.tame o P.size.r_pos hb ?_ P.inner.pass.visits.long
    (mul_le_mul_of_nonneg_right c.visit P.hW.le)⟩
  obtain ⟨_,hd,_⟩ := hs
  have h₀ := m.left_time m.lo_on
  refine ⟨_,on_box (s := sl) hd.1 o.room.1 o.room.2.1 m.lo_on.1 h₀,h₀,?_⟩
  rw [hp.lo]
  exact le_trans (m.controlled.1.1 _ m.lo_on h₀)
    (mul_le_mul_of_nonneg_right (by linarith : c.L₀ ≤ c.L₀+2) P.hW.le)

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
