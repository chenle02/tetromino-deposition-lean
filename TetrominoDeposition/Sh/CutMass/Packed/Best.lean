/- Le Chen. A4. A finite choice for the common central gain. There is no compactness assumption on real cuts. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Extract
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (gain Segment)
open Shells.Count.Exc (Portion)
open Shells.CuttingPlanarity (cutting site_initial)

variable {n m : Counts} {d : Data} {v K r b h L : ℝ} {S : Scales} {z : Point}
  {A : Sources} {p q : History}

namespace Change

variable (C : Change S d n m v K r b h L z)
include C

lemma seed : ∃ q, CorePiece d z b (S.W r) m q ∧ h ≤ gain v q := by
  obtain ⟨q,⟨hq,hs,hl,hu,hc⟩,hv⟩ := C.control.1
  have hi := hc _ ⟨hs.1,le_rfl,hs.2.2.1⟩
  rw [show q.site q.first = q.start from site_initial hq.1] at hi
  exact ⟨q,⟨⟨hq,hs,hl,hu,fun a ha => (hc a ha).trans (by linarith only [C.hw])⟩,
    hi,hc _ ⟨hs.2.1,hs.2.2.1,le_rfl⟩⟩,hv⟩

lemma single (hc : AtCentre S d n v K r z.1 z.2 A p) :
    ∃ q, CorePiece d z b (S.W r) m q ∧ h ≤ gain v q ∧
      value m d v A ≤ value n d v A + 4*(K*S.B r) + gain v q := by
  obtain ⟨q,hq,hv⟩ := C.seed
  by_cases ht : value m d v A ≤ value n d v A + 4*(K*S.B r) + gain v q
  · exact ⟨q,hq,hv,ht⟩
  obtain ⟨w,hw,i,hi₀,he⟩ := (Site.maximum_eq C.new A d.T).1
  have hw' : value m d v A = A.offer i + gain v w := by
    rw [value,he,gain_eq hw,add_sub_assoc]
  obtain ⟨u,hu,_,hu'⟩ := C.extract hc hw hi₀ (by linarith only [hw',ht,hv,C.pos,C.hh])
  exact ⟨u,hu,by linarith only [hw',ht,hu',hv],hw'.trans_le hu'⟩

lemma best (ha : AtCentre S d n v K r z.1 z.2 d.A p)
    (hb : AtCentre S d n v K r z.1 z.2 d.right q) :
    ∃ u, CorePiece d z b (S.W r) m u ∧ h ≤ gain v u ∧
      value m d v d.A ≤ value n d v d.A + 4*(K*S.B r) + gain v u ∧
      value m d v d.right ≤ value n d v d.right + 4*(K*S.B r) + gain v u := by
  obtain ⟨x,hx,hx',hs⟩ := C.single ha
  obtain ⟨y,hy,hy',ht⟩ := C.single hb
  rcases le_total (gain v x) (gain v y) with hxy|hyx
  · exact ⟨y,hy,hy',hs.trans (by gcongr),ht⟩
  · exact ⟨x,hx,hx',hs,ht.trans (by gcongr)⟩

lemma high {w : History} (hc : AtCentre S d n v K r z.1 z.2 A w)
    (hl : value n d v A + h - 4*(K*S.B r) ≤ value m d v A)
    (hp : d.nearWinner m A (8*(K*S.B r)) p) :
    ∃ q, CorePiece d z b (S.W r) m q ∧ Embedded p q ∧ h-100*(K*S.B r) ≤ gain v q := by
  obtain ⟨hp,_,⟨i,hi₀,rfl⟩,_,hs⟩ := hp
  have he : value m d v A - (A.offer i + gain v p) ≤ 8*(K*S.B r) := by
    rw [value,gain_eq hp]
    linarith only [hs]
  obtain ⟨u,hu,hu',hv⟩ := C.extract hc hp hi₀ (by linarith only [he,hl,C.pos,C.hh])
  exact ⟨u,hu,hu',by linarith only [he,hl,hv,C.pos]⟩

end Change

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
