/- Le Chen. The lower bound at zero and the comparisons through every window site. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Road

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

lemma changed_path (J : Bool) :
    ∃ p, Priced t J p (sk.best J + (∑ j, σ j)*S.B r - (4*a.e+6*η+2*a.τ)*S.B r) ∧
      p.site (lo r h) = i ∧ p.site (hi r h) = i := by
  obtain ⟨l,hl⟩ := P.road_in J
  obtain ⟨d,hd,h₁,h₂⟩ := U.through J (.inr rfl)
  obtain ⟨u,hu⟩ := P.road_out
  obtain ⟨p,⟨b,hp,hb⟩,he⟩ := P.attach_outer J ((l.thenPath d).thenPath u)
  have hm (x : Layer) (hx : x ∈ Icc (west r) (east r)) :
      p.site x = d.path.site x := by
    have h₃ : startBand r ≤ west r := Interior.cyl_before (by linarith [P.size.r_pos])
    have h₄ : east r ≤ endBand r := Interior.cyl_before (by linarith [P.size.r_pos])
    rw [he _ ⟨h₃.trans hx.1,hx.2.trans h₄⟩,Leg.left _ _ hx.2,Leg.right _ _ hx.1]
  obtain ⟨h₃,h₄,h₅,h₆⟩ := P.layer_order
  refine ⟨p,⟨_,hp,?_⟩,(hm _ ⟨h₃,(h₄.trans h₅).trans h₆⟩).trans h₁,
    (hm _ ⟨h₃.trans (h₄.trans h₅),h₆⟩).trans h₂⟩
  rw [Leg.price,Leg.price] at hb
  rw [Fin.sum_univ_four]
  linarith only [hl,hd,hu,hb]

end Point

namespace Stage
variable (H : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include H

lemma best_lower (J : Bool) :
    sk.best J + (∑ j, σ j)*S.B r - a.ζ*S.B r ≤ t.best J := by
  obtain ⟨_,⟨_,hp,he⟩,_⟩ := H.center.changed_path J
  have hm : 4*a.e+6*g.η+2*a.τ ≤ a.ζ := by
    unfold Match.Radii.Wide.Fine.Last.ζ
    linarith [g.seven,a.slack,g.posε]
  linarith only [Board.runs_best H.around hp,he,mul_le_mul_of_nonneg_right hm H.size.B_pos.le]

lemma compare (J : Bool) (hi' : nearSite (f.w*S.W r) i) :
    (∃ p, Priced sl J p (sl.best J - a.ω*S.B r) ∧
      p.site (lo r h) = i ∧ p.site (hi r h) = i) ∧
    (∃ p, Priced t J p (sk.best J + (∑ j, σ j)*S.B r - a.ω*S.B r) ∧
      p.site (lo r h) = i ∧ p.site (hi r h) = i) := by
  have V := H.point hi'
  obtain ⟨p,⟨x,hx,hy⟩,he⟩ := V.original J
  refine ⟨⟨p,⟨x,hx,?_⟩,he⟩,V.changed_path J⟩
  unfold Match.Radii.Wide.Fine.Last.ω
  linarith only [hy,mul_pos a.pose H.size.B_pos]

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
