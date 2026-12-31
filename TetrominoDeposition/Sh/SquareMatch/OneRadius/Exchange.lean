/- Le Chen. Meeting before the first face and after the second face. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Agreement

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

variable {d : Layer} {i j : ℤ} {l m : ℝ} {p u : History}

lemma entries (J : Bool) (hi : nearSite (f.w*S.W r) i) (hj : nearSite (f.w*S.W r) j) :
    sl.base.entry (lo r h) J i + t.base.entry (lo r h) J j ≤
      sl.base.entry (lo r h) J j + t.base.entry (lo r h) J i := by
  obtain ⟨p,_,ep,hp⟩ := P.old_best J (.inl rfl) hi
  obtain ⟨u,_,eu⟩ := P.new_best J (.inl rfl) hj
  obtain ⟨z,m,q,hq,ht,hl,_⟩ := P.recover_best eu
  have O := P.inner.small.orig
  obtain ⟨d,⟨hd,_,he⟩,h₁,h₂⟩ := (O.meets J p q).1 hp ht (-(3*r/8))
    (by linarith [P.size.r_pos]) (by linarith [P.size.r_pos])
  have h₃ : west r ≤ d := (earlier (a := west r) (b := d)
    (show -(r/2) < time d by linarith [P.size.r_pos])).le
  have h₄ : d ≤ lo r h := (earlier (a := d) (b := lo r h)
    (show time d < -(h*r) by linarith [P.size.r_pos,P.small_h])).le
  have h₅ := P.active eu.run hd.1 h₃ (h₄.trans (P.layer_order.2.1.trans
    (P.layer_order.2.2.1.trans P.layer_order.2.2.2)))
  exact trade_left O.good P.around ep eu ⟨hd,h₅,he.trans
    ((hq.west _ hd.1 ⟨h₁,h₂⟩).trans (hl _ h₅ (by linarith [P.size.r_pos])))⟩ h₄
    (P.old_same hp (.inl ⟨h₃,le_rfl⟩)) (m.new_same_left eu.run hl h₃)

lemma exits (hi' : nearSite (f.w*S.W r) i) (hj : nearSite (f.w*S.W r) j) :
    sl.base.exit (hi r h) i + t.base.exit (hi r h) j ≤
      sl.base.exit (hi r h) j + t.base.exit (hi r h) i := by
  obtain ⟨p,_,ep,hp⟩ := P.old_best true (.inr rfl) hi'
  obtain ⟨u,_,eu⟩ := P.new_best true (.inr rfl) hj
  obtain ⟨z,m,q,hq,ht,_,hl⟩ := P.recover_best eu
  have O := P.inner.small.orig
  obtain ⟨d,⟨hd,_,he⟩,h₁,h₂⟩ := (O.meets true p q).1 hp ht (r/4)
    (by linarith [P.size.r_pos]) (by linarith [P.size.r_pos])
  have h₃ : d ≤ east r := (earlier (a := d) (b := east r)
    (show time d < r/2 by linarith [P.size.r_pos])).le
  have h₄ : hi r h ≤ d := (earlier (a := hi r h) (b := d)
    (show h*r < time d by linarith [P.size.r_pos,P.small_h])).le
  have h₅ := P.active eu.run hd.1 (P.layer_order.1.trans (P.layer_order.2.1.trans
    (P.layer_order.2.2.1.trans h₄))) h₃
  exact trade_right O.good P.around ep eu ⟨hd,h₅,he.trans
    ((hq.east _ hd.1 ⟨h₁,h₂⟩).trans (hl _ h₅ (by linarith [P.size.r_pos])))⟩ h₄
    (P.old_same hp (.inr ⟨le_rfl,h₃⟩)) (m.new_same_right eu.run hl h₃)

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
