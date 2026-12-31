/- Le Chen. Carrying the two detours across clocks by the common range bound. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Detour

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

lemma carry {d e : Layer} {j k : ℤ} (p : Leg sl.axis d e j k)
    (he : (west r ≤ d ∧ e ≤ lo r h) ∨ (hi r h ≤ d ∧ e ≤ east r))
    (hd : nearTime (8*r) d) (ht : nearTime (8*r) e)
    (hn : nearSite (c.K*S.W r) j ∨ nearSite (c.K*S.W r) k)
    (hv : cost v p.path ≤ c.A₂*S.B r) :
    Endpoints t.axis none d e j k p.path := by
  have h₁ := p.ends.1
  have hc := (P.inner.pass.carry.paths _ h₁.1 (h₁.2.1.symm ▸ hd)
    (h₁.2.2.symm ▸ ht) (by rw [p.ends.2.1,p.ends.2.2]; exact hn)).2.2 hv
  apply Match.persist_ends p.ends
  intro u hl hu i
  obtain ⟨h,h'⟩ := P.inner_band he hl hu
  have hm := p.active (before_layer _ _) hl ((before_after _).le.trans hu)
  have hx := hc.1 _ hm (h'.trans (by linarith [P.size.r_pos]))
  have he' : E.bound c.K c.A₂ < D := by
    linarith [E.one_le c.K_one c.A₂_one,P.box,c.box.2.2.2.2.2]
  exact (P.inner_eq h h' (lt_of_le_of_lt hx (mul_lt_mul_of_pos_right he' P.hW)) i).symm

lemma carry_return {i : ℤ} {p : History}
    (hp : Endpoints X none (lo r h) (hi r h) i i p) :
    Endpoints t.axis none (lo r h) (hi r h) i i p := by
  apply Match.persist_ends hp
  intro u hl hu j
  apply Iff.symm
  apply P.off
  intro he
  obtain ⟨_,hk⟩ := P.strip _ he
  have ht : r/2 < |u| := (strip_between hk).1
  have ha : -(h*r) ≤ u := time_mono hl
  have hb : u ≤ h*r := time_mono hu
  exact ht.not_ge (abs_le.mpr ⟨by linarith [P.small_h,P.hr],by linarith [P.small_h,P.hr]⟩)

end Stage

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl} {η : ℝ} {i : ℤ}

namespace Point
variable (U : Point P η i)
include U

lemma limit : (E.bound c.K₁ 1 + 2*η)*S.B r ≤ c.A₂*S.B r :=
  mul_le_mul_of_nonneg_right (by
    linarith [c.offsets,c.two,c.cost₂,U.small,E.one_le c.K_one (le_refl (1:ℝ))])
    P.size.B_pos.le

lemma carry_left (J : Bool) (p : Leg sl.axis (west r) (lo r h) ((ql J).site (west r)) i)
    (hp : cost v p.path ≤ head v (ql J) (after 0) - head v (ql J) (west r) + 2*η*S.B r) :
    Endpoints t.axis none (west r) (lo r h) ((ql J).site (west r)) i p.path := by
  refine P.carry p (.inl ⟨le_rfl,le_rfl⟩) P.layers.1 P.layers.2.1 (.inr U.near) ?_
  have hv := (P.inner.small.wit.runs J).1.1
  have h₁ := (abs_le.mp (P.inner.small.tail_diff J (before_layer _ _) P.layers.1
    (after_layer _ _) (at_zero P.size.r_pos))).2
  have h₂ := full_cost hv v (west r)
  have h₃ := full_cost hv v (after 0)
  unfold west at hp h₂
  linarith only [h₁,h₂,h₃,hp,U.limit]

lemma carry_right (p : Leg sl.axis (hi r h) (east r) i ((ql true).site (east r)))
    (hp : cost v p.path ≤ tail v (ql true) (after 0) - tail v (ql true) (east r) + 2*η*S.B r) :
    Endpoints t.axis none (hi r h) (east r) i ((ql true).site (east r)) p.path := by
  refine P.carry p (.inr ⟨le_rfl,le_rfl⟩) P.layers.2.2.1 P.layers.2.2.2 (.inl U.near) ?_
  have h₁ := (abs_le.mp (P.inner.small.tail_diff true (after_layer _ _) (at_zero P.size.r_pos)
    (before_layer _ _) P.layers.2.2.2)).2
  unfold east at hp
  linarith only [h₁,hp,U.limit]

end Point

end TetrominoDeposition.Sh.SquareMatch.Join
