/- Le Chen. The two exterior pieces stay on the unmodified clocks. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Through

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

def startBand (r : ℝ) := before (-(2*r))
def endBand (r : ℝ) := before (2*r)

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma exterior_eq {x : ℝ} (hx : 2*r ≤ |x|) (z : Tag) :
    Launch sk.axis x z ↔ Launch t.axis x z := by
  have hn : (x,z) ∉ Q := by
    intro he
    obtain ⟨_,hj⟩ := P.strip _ he
    exact (strip_between hj).2.not_ge hx
  have ho := P.outside x z (fun e => by linarith [e.1,P.size.r_pos])
  exact ho.symm.trans (P.off x z hn).symm

lemma attach_outer (J : Bool)
    (u : Leg t.axis (startBand r) (endBand r) ((qk J).site (startBand r))
      ((qk true).site (endBand r))) :
    ∃ p, Priced t J p (sk.best J - (inPrice sk v qk bk J (startBand r) +
      outPrice v qk (endBand r) + cost v u.path)) ∧
      ∀ d ∈ Icc (startBand r) (endBand r), p.site d = u.path.site d := by
  have O := P.outer.small
  have h₁ := (O.wit.runs J).1
  have h₂ := (O.wit.runs true).1
  have h₃ := O.onBox J (before_layer _ (-(2*r))) (abs_le.mpr (by
    change -(8*r) ≤ -(2*r) ∧ -(2*r) ≤ 8*r
    constructor <;> linarith [P.size.r_pos]))
  have h₄ := O.onBox true (before_layer _ (2*r)) (abs_le.mpr (by
    change -(8*r) ≤ 2*r ∧ 2*r ≤ 8*r
    constructor <;> linarith [P.size.r_pos]))
  have hp := section_of h₁.1 (on_first h₁.1) h₃ h₃.2.1
  have hq := section_of h₂.1 h₄ (on_last h₂.1) h₄.2.2
  have hl := Match.persist_ends hp (Y := t.axis) (fun x _ hx j =>
    P.exterior_eq (by linarith [neg_le_abs x,show x ≤ -(2*r) from time_mono hx]) _)
  have hr := Match.persist_ends hq (Y := t.axis) (fun x hx _ j =>
    P.exterior_eq ((show 2*r ≤ x from time_mono hx).trans (le_abs_self x)) _)
  let l : Leg t.axis (first sk.base) (startBand r) (qk J).start ((qk J).site (startBand r)) :=
    ⟨_,⟨hl.1.1,hl.1.2.1.trans h₁.2.1,hl.1.2.2⟩,hl.2.1.trans (site_initial h₁.1),hl.2.2⟩
  let d : Leg t.axis (endBand r) (last sk.base) ((qk true).site (endBand r)) (qk true).finish :=
    ⟨_,⟨hr.1.1,hr.1.2.1,hr.1.2.2.trans h₂.2.2⟩,hr.2⟩
  let y := (l.thenPath u).thenPath d
  have hm : t.Runs J y.path (bk J) := by
    constructor
    · rw [P.ends.1,P.ends.2]
      exact y.ends.1
    rw [P.offers,y.ends.2.1]
    exact (O.wit.runs J).2
  refine ⟨_,⟨_,hm,sub_le_comm.mpr ?_⟩,fun x ht => (Leg.left _ _ ht.2).trans (Leg.right _ _ ht.1)⟩
  have he := excess P.around hm.1 J (bk J) v
  have hc : classCost t v J = classCost sk v J + sk.best J - t.best J := by
    unfold classCost Board.hor
    rw [P.same.1]
    ring
  have hd : cost v y.path = head v (qk J) (startBand r) + cost v u.path +
      tail v (qk true) (endBand r) := by
    unfold y
    rw [Leg.price,Leg.price]
    rfl
  unfold inPrice outPrice
  linarith only [he,hc,hd]

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
