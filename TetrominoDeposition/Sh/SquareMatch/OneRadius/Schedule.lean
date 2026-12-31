/- Le Chen. Choosing the lines before any modifications, with common bounds on the
offsets. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Tests

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)

variable {S : Scales} {r D₀ ξ ξ' w τ R : ℝ} {s : Board}

theorem Outside.at_triple {v K L δ η K' L' δ' η' : ℝ} {q : Bool → History} {c : Bool → ℝ}
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (hK : K ≤ K')
    (hC : Connections s.axis v r (S.W r) (S.B r) 8 K' (1/16) L' δ' η')
    (hP : LongPaths s.axis v r (S.W r) (S.B r) 8 K' L' δ' η' R)
    (hδ : 0 ≤ δ') (hδ' : δ' ≤ 1/4) (hK' : K' ≤ D₀) (hL' : L' ≤ D₀) :
    Outside S v r D₀ ξ ξ' w τ R K' L' δ' η' s q c where
  orig := h.orig
  wit := { h.wit with
    range := fun J d hd ht => (h.wit.range J d hd ht).trans
      (mul_le_mul_of_nonneg_right hK h.pos.2.1) }
  conn := hC
  long := hP
  pos := ⟨h.pos.1,h.pos.2.1,h.pos.2.2.1,hδ,hδ'⟩
  small := h.small
  radii := ⟨hK',hL'⟩

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}

/-- An original system with its witnesses q, of offers b, at the triples of the constants: for
the lines, the window, the motion near the cut and the rebuilding. -/
structure Equipped (a : g.Last) (S : Scales) (v r D h R : ℝ) (s : Board) (q : Bool → History)
    (b : Bool → ℝ) : Prop where
  regular : RegularAxis s.axis
  pass : AllPass g S v r D h R s.axis
  small : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K₁ (E.bound c.K₁ 1) (E.d c.K₁ 1 f.η₁) f.η₁ s q b
  window : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K (E.bound c.K 1) (E.d c.K 1 f.ηc) f.ηc s q b
  motion : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K (E.bound c.K 1) (E.d c.K 1 g.η') g.η' s q b
  middle : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K (E.bound c.K 1) (E.d c.K 1 g.η) g.η s q b

theorem equip (hz : Sizes g S r) (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) (hX : RegularAxis s.axis)
    (hO : Original S r c.D₀ ξ ξ' f.w a.τ R s) (hT : Tested E (g.tests D) S v r h R s.axis) :
    ∃ q b, Equipped a S v r D h R s q b := by
  have hW : 0 ≤ S.W r := zero_le_one.trans hz.one
  have P := all_pass hT hz.r_pos.le hW
  have hτ : a.τ ≤ ξ := (a.lines h1 h' D).2.2.2.2.1
  obtain ⟨q,b,hq⟩ := has_witnesses hO hz.r_pos hz.one hz.B_pos.le (hτ.trans h1) c.wit₁ P.witness.long
  have small : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K₁ (E.bound c.K₁ 1) (E.d c.K₁ 1 f.η₁) f.η₁
      s q b := ⟨hO,hq,P.offsets.conn,P.offsets.long,
    ⟨hz.r_pos,hW,hz.B_pos.le,(E.d_pos c.one₁ le_rfl f.pos₁).le,E.d_quarter _ _ _⟩,⟨hτ,h1⟩,
    c.tame₁⟩
  have hK : c.K₁ ≤ c.K := by linarith [c.sites,c.ends,c.one₁]
  exact ⟨q,b,hX,P,small,
    small.at_triple hK P.window.conn P.window.long
      (E.d_pos c.K_one le_rfl f.posc).le (E.d_quarter _ _ _) c.tame.1 c.tame.2,
    small.at_triple hK P.motion.conn P.motion.long
      (E.d_pos c.K_one le_rfl g.pos').le (E.d_quarter _ _ _) c.tame.1 c.tame.2,
    small.at_triple hK P.middle.conn P.middle.long
      (E.d_pos c.K_one le_rfl g.pos).le (E.d_quarter _ _ _) c.tame.1 c.tame.2⟩

/-- The lines of the four strips that one original gives. In an assignment (k,k') strips 1 and 4
use those of k, strips 2 and 3 those of k'. -/
def chosen (S : Scales) (v r : ℝ) (s : Board) (q : Bool → History) (b : Bool → ℝ) :
    ∀ i : Fin 4, Fin (stripLines i) → Datum :=
  drawnLines S v r (level v q) (level v q) s s q q b b meetAt 0

namespace Equipped

variable (e : Equipped a S v r D h R s q b) (hz : Sizes g S r) (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ)
include e hz h1 h'

theorem allowed (i : Fin 4) : Allowed c.Dc f.δs (stripSpan i) (chosen S v r s q b i) := by
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have h2 : 2 ≤ E.d c.K₁ 1 f.η₁*S.W r := by
    have := hz.lines
    unfold Radii.Wide.δs at this
    linarith
  obtain ⟨-,-,h3,h4,-⟩ := a.lines h1 h' D
  have hτ := a.posτ.le
  have hη := f.pos₁
  fin_cases i
  · exact allowed₁ e.regular hz.B_pos hW e.small h2 h3 hτ hη c.sites c.offsets le_rfl h4
  · exact allowed₂ e.regular hz.B_pos hW e.small h2 h3 hτ hη c.sites c.offsets le_rfl h4
  · exact allowed₃ hz.B_pos hW e.small h2 h3 hη _ c.sites c.offsets
  · exact allowed₄ hz.B_pos hW e.small h2 h3 hη _ c.sites c.offsets

/-- The offsets at the inner ends of the lines. -/
theorem offsets (J : Bool) : |leadAt S v r (level v q) s q b J (-(r/2))| ≤ c.Dc ∧
    |aft v (S.B r) (level v q) (q true) (r/2)| ≤ c.Dc := by
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have hr := hz.r_pos
  have h2 : 2 ≤ E.d c.K₁ 1 f.η₁*S.W r := by
    have := hz.lines
    unfold Radii.Wide.δs at this
    linarith
  obtain ⟨-,-,h3,-⟩ := a.lines h1 h' D
  have k : |r/2| = r/2 := abs_of_pos (by linarith)
  exact ⟨(datum_bounds hz.B_pos hW e.small h2 h3 f.pos₁ c.offsets J
      (by rw [abs_neg,k]; linarith) (by rw [abs_neg,k]; linarith)).2.1,
    (datum_bounds hz.B_pos hW e.small h2 h3 f.pos₁ c.offsets true
      (by rw [k]; linarith) (by rw [k]; linarith)).2.2⟩

end Equipped

end TetrominoDeposition.Sh.SquareMatch.Join
