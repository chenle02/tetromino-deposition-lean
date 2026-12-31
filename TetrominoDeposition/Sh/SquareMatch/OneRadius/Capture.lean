/- Le Chen. Catching all contenders once the two comparison paths are available. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Sides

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

lemma best_bounds (J : Bool) (hl : sk.best J + (∑ i, σ i)*S.B r - a.ζ*S.B r ≤ t.best J) :
    |t.best J - sk.best J - (∑ i, σ i)*S.B r| ≤ S.B r := by
  have h := a.arrays P.order
  have hz := mul_le_mul_of_nonneg_right
    (show a.ζ ≤ 1 by linarith [h.2.1,P.order,P.one,a.posτ]) P.size.B_pos.le
  exact abs_le.mpr ⟨by linarith only [hl,hz],by linarith only [P.best_upper J,hz]⟩

lemma catches {L : ℝ} (hL : 5*L ≤ a.τ*S.B r)
    (hl : ∀ J, sk.best J + (∑ i, σ i)*S.B r - a.ζ*S.B r ≤ t.best J) :
    (windows S r D h f.w).Catches t.base L := by
  intro opt ho J p i u x hu hx
  obtain ⟨z,hz,he,hp,hq,hi⟩ := P.optional ho hu
  have hh := a.arrays P.order
  have h₁ : 0 < ξ' := by linarith [hh.1,hh.2.1,a.posτ]
  have hy : 2*a.ζ+a.τ ≤ ξ'/2 := by linarith [hh.1,hh.2.1,a.posτ]
  have h₂ : z.value v - classCost sk v J + (∑ i, σ i)*S.B r + a.ζ*S.B r ≤ ξ'/2*S.B r := by
    rw [hz.excess P.outer.small.orig.good,he]
    change t.best J - _ ≤ x at hx
    linarith only [hL,hx,hl J,mul_le_mul_of_nonneg_right hy P.size.B_pos.le]
  obtain ⟨m,y,hr,l,hy,hh',hd⟩ := P.recover hz h₂ (by linarith [P.order])
  have h₃ := mul_le_mul_of_nonneg_right (show ξ'/2 ≤ ξ' by linarith) P.size.B_pos.le
  obtain ⟨h₄,h₅⟩ := m.faces hr ⟨_,hy,by linarith only [hh',h₃],hd⟩
  have hw (d) : p.site (t.base.place d) - t.base.o.2 = z.left.site d := by
    rw [hp,local_site]
  have hv (d) : u.site (t.base.place d) - t.base.o.2 = z.right.site d := by
    rw [hq,local_site]
  refine ⟨?_,?_,?_,m.shift_inside hi,?_⟩
  · rw [hw]; exact h₄
  · rw [hv]; exact h₅
  · intro d he hl' hu'
    rw [hw]
    exact m.west_inside he hl' hu'
  intro d he hl' hu'
  rw [hv]
  exact m.east_inside he hl' hu'

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
