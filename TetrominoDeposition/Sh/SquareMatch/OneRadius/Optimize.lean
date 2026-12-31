/- Le Chen. Maximizers through either face enter the two meeting tests. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Trade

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

lemma on_face (hd : d = lo r h ∨ d = hi r h) : IsLayer none d ∧ nearTime (8*r) d := by
  rcases hd with rfl|rfl
  · exact ⟨before_layer _ _,P.layers.2.1⟩
  exact ⟨after_layer _ _,P.layers.2.2.1⟩

lemma old_best (J : Bool) (hd : d = lo r h ∨ d = hi r h) (hn : nearSite (f.w*S.W r) i) :
    ∃ p l, Exact sl J d i (sl.best J - a.ω*S.B r) p l ∧
      sl.Tame J (ξ*S.B r) (8*r) (c.D₀*S.W r) p := by
  obtain ⟨q,hq,hl,hu⟩ := (P.compare J hn).1
  have O := P.inner.small.orig
  obtain ⟨h₁,h₂⟩ := P.on_face hd
  have hv : q.On none d := by
    obtain ⟨_,he,_⟩ := hq
    exact on_box (s := sl) he.1 O.room.1 O.room.2.1 h₁ h₂
  obtain ⟨p,l,he⟩ := exact_of O.good hq hv (hd.elim (fun e => e.symm ▸ hl) (fun e => e.symm ▸ hu))
  have ha := a.arrays P.order
  have hb : a.ω ≤ ξ := by linarith [ha.1,ha.2.2.1,ha.2.2.2.1,a.posτ]
  have hfull : Full sl J p (ξ*S.B r) :=
    ⟨l,he.run,by linarith only [he.high,mul_le_mul_of_nonneg_right hb P.size.B_pos.le]⟩
  refine ⟨p,l,he,hfull.tame O P.size.r_pos ?_ ⟨d,he.active,h₂,?_⟩ P.inner.pass.witness.long
    (mul_le_mul_of_nonneg_right (c.wit₁.trans c.tame₁.1) P.hW.le)⟩
  · simpa using mul_le_mul_of_nonneg_right P.one P.size.B_pos.le
  rw [he.site]
  exact le_trans hn (mul_le_mul_of_nonneg_right (by linarith [f.quarter]) P.hW.le)

lemma new_best (J : Bool) (hd : d = lo r h ∨ d = hi r h) (hn : nearSite (f.w*S.W r) i) :
    ∃ p l, Exact t J d i (sk.best J + (∑ k, σ k)*S.B r - a.ω*S.B r) p l := by
  obtain ⟨q,hq,hl,hu⟩ := (P.compare J hn).2
  obtain ⟨h₁,h₂⟩ := P.on_face hd
  have hv : q.On none d := by
    obtain ⟨_,he,_⟩ := hq
    exact on_box (s := t) he.1 P.span.1 P.span.2 h₁ h₂
  exact exact_of P.around hq hv (hd.elim (fun e => e.symm ▸ hl) (fun e => e.symm ▸ hu))

lemma recover_best (e : Exact t J d i (sk.best J + (∑ k, σ k)*S.B r - a.ω*S.B r) p l) :
    ∃ (z : Walk) (m : Passage P z J) (q : History), m.Result q ∧
      sl.Tame J (ξ*S.B r) (8*r) (c.D₀*S.W r) q ∧
      (∀ u, p.On none u → time u < 0 → z.left.site u = p.site u) ∧
      (∀ u, p.On none u → 0 < time u → z.right.site u = p.site u) := by
  obtain ⟨z,hz,hv,hl,hu⟩ := P.split_run e.run
  have h := a.arrays P.order
  have hk : 0 < ξ := by linarith [f.apart,f.pos₁]
  have h₁ : a.ω+a.ζ ≤ ξ/2 := by linarith [h.2.2.2.1,a.posτ]
  have h₂ : z.value v - classCost sk v J + (∑ k, σ k)*S.B r + a.ζ*S.B r ≤ ξ/2*S.B r := by
    rw [hz.excess P.outer.small.orig.good,hv]
    linarith only [e.high,mul_le_mul_of_nonneg_right h₁ P.size.B_pos.le]
  obtain ⟨m,q,hq,x,hx,hy,he⟩ := P.recover hz h₂ (by linarith)
  refine ⟨z,m,q,hq,⟨x,hx,?_,he⟩,hl,hu⟩
  linarith only [hy,mul_pos hk P.size.B_pos]

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
