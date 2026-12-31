/- Le Chen. The four exact strip crossings and cancellation of the witness offsets. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Outer
public import TetrominoDeposition.Exchange.MatchCrossings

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

lemma cross_strip {x b d e u : ℝ} {l : Datum}
    (h : Follows S v x r d e u l X) (hb : x+d*r = b) :
    ∃ p, Endpoints X none (before x) (before b) (round (S.W r*l.1)) (round (S.W r*l.2.1)) p ∧
      cost v p ≤ (-u + l.2.2 + e)*S.B r := by
  obtain ⟨p,hp,h₁,h₂,_,h₃⟩ := h
  exact ⟨p,⟨hb ▸ hp,h₁,h₂⟩,h₃⟩

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma road_in (J : Bool) :
    ∃ p : Leg t.axis (startBand r) (west r) ((qk J).site (startBand r)) ((ql J).site (west r)),
      inPrice sk v qk bk J (startBand r) + cost v p.path ≤
        inPrice sl v ql bl J (west r) + (-(σ 0+σ 1)+2*a.e)*S.B r := by
  obtain ⟨j,hj⟩ : ∃ j, cls j = J := by
    cases J
    · exact ⟨1,rfl⟩
    exact ⟨0,rfl⟩
  have f₁ : Follows S v (-(2*r)) r 1 a.e (σ 0)
      (line₁ S v r (level v qk) sk qk bk meetAt J) t.axis := by
    rw [← hj]
    exact P.follows 0 j
  have f₂ : Follows S v (-r) r (1/2) a.e (σ 1)
      (line₂ S v r (level v ql) sl ql bl meetAt J) t.axis := by
    rw [← hj]
    exact P.follows 1 j
  obtain ⟨x,hx,cx⟩ := cross_strip f₁ (b := -r) (by ring)
  obtain ⟨y,hy,cy⟩ := cross_strip f₂ (b := -(r/2)) (by ring)
  simp only [line₁,line₂,Match.round_site P.hW] at hx hy
  let l : Leg t.axis (startBand r) (before (-r)) ((qk J).site (startBand r))
      (round (S.W r*meetAt J)) := ⟨x,hx⟩
  let u : Leg t.axis (before (-r)) (west r) (round (S.W r*meetAt J))
      ((ql J).site (west r)) := ⟨y,hy⟩
  refine ⟨l.thenPath u,?_⟩
  rw [Leg.price]
  change cost v x ≤ (-σ 0 + -leadAt S v r (level v qk) sk qk bk J (-(2*r))+a.e)*S.B r at cx
  change cost v y ≤ (-σ 1 + leadAt S v r (level v ql) sl ql bl J (-(r/2))+a.e)*S.B r at cy
  rw [leadAt,add_mul,add_mul,neg_mul (_ / _),div_mul_cancel₀ _ P.size.B_pos.ne'] at cx
  rw [leadAt,add_mul,add_mul,div_mul_cancel₀ _ P.size.B_pos.ne'] at cy
  dsimp only [l,u,inPrice,startBand,west]
  linarith only [cx,cy]

lemma road_out :
    ∃ p : Leg t.axis (east r) (endBand r) ((ql true).site (east r)) ((qk true).site (endBand r)),
      outPrice v qk (endBand r) + cost v p.path ≤
        outPrice v ql (east r) + (-(σ 2+σ 3)+2*a.e)*S.B r := by
  have f₃ : Follows S v (r/2) r (1/2) a.e (σ 2)
      (line₃ S v r (level v ql) ql 0) t.axis := P.follows 2 ⟨0,by decide⟩
  have f₄ : Follows S v r r 1 a.e (σ 3)
      (line₄ S v r (level v qk) qk 0) t.axis := P.follows 3 ⟨0,by decide⟩
  obtain ⟨x,hx,cx⟩ := cross_strip f₃ (b := r) (by ring)
  obtain ⟨y,hy,cy⟩ := cross_strip f₄ (b := 2*r) (by ring)
  simp only [line₃,line₄,Match.round_site P.hW] at hx hy
  let l : Leg t.axis (east r) (before r) ((ql true).site (east r)) (round (S.W r*0)) := ⟨x,hx⟩
  let u : Leg t.axis (before r) (endBand r) (round (S.W r*0)) ((qk true).site (endBand r)) :=
    ⟨y,hy⟩
  refine ⟨l.thenPath u,?_⟩
  rw [Leg.price]
  change cost v x ≤ (-σ 2 + aft v (S.B r) (level v ql) (ql true) (r/2)+a.e)*S.B r at cx
  change cost v y ≤ (-σ 3 + -aft v (S.B r) (level v qk) (qk true) (2*r)+a.e)*S.B r at cy
  rw [aft,add_mul,add_mul,div_mul_cancel₀ _ P.size.B_pos.ne'] at cx
  rw [aft,add_mul,add_mul,neg_mul (_ / _),div_mul_cancel₀ _ P.size.B_pos.ne'] at cy
  dsimp only [l,u,outPrice,east,endBand]
  linarith only [cx,cy]

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
