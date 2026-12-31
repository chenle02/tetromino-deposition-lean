/- Le Chen. Cancellation of both exterior offsets without assuming the incoming indices
agree. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Passage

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

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl}

namespace Passage
variable (m : Passage P z J)
include m

def frontPrice := leadAt S v r (level v qk) sk qk bk m.i (-(2*r))
def lastPrice (_m : Passage P z J) := aft v (S.B r) (level v qk) (qk true) (2*r)
def incoming := leadAt S v r (level v ql) sl ql bl m.j (-(r/2))
def outgoing (_m : Passage P z J) := aft v (S.B r) (level v ql) (ql true) (r/2)
def penalty := if m.i = J then 0 else ξ

lemma front : classCost sk v J - level v qk +
    (m.frontPrice + m.penalty - (g.η+a.τ))*S.B r ≤ z.partialCost v (before (m.x 0)) := by
  have ext := P.before_first m.run m.parts
  have h₀ := m.trace 0
  have h₁ := h₀.inp
  rw [m.lx 0 (by decide)] at h₁
  change |(z.left.site (before (m.x 0)) : ℝ)/S.W r -
    ((qk m.i).site (before (-(2*r))) : ℝ)/S.W r| ≤ _ at h₁
  have h₂ : -(2*r) < m.x 0 := (m.parts.begin_mem 0).1
  have h₃ : m.x 0 ≤ -(2*r)+a.e*r := h₀.start
  have hr := P.size.r_pos
  have h₄ := (a.found P.one P.order).2.2.1
  have h₅ := mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left a.pose.le (show 1 ≤ 1+c.Dc by linarith [c.two])).trans h₄) hr.le
  rw [Walk.partialCost,ite_eq_left (show time (before (m.x 0)) ≤ 0 from (m.xneg 0 (by decide)).le)]
  refine P.outer.middle.enter ext.1 (i := m.i) (J := J) ?_ (m.xin 0) ?_ ?_ ?_
    P.size.B_pos (level v qk)
  · rw [ext.2.1]
    exact m.run.start
  · change |-(2*r) - m.x 0| ≤ _
    rw [abs_of_neg (sub_neg.mpr h₂)]
    linarith
  · rw [ext.2.2,← m.lx 0 (by decide)]
    exact le_trans (m.xbound 0) (mul_le_mul_of_nonneg_right
      (by linarith [c.eq₀,c.ends]) P.hW.le)
  · rw [ext.2.2]
    exact (normalize P.hW h₁).trans (mul_le_mul_of_nonneg_right h₄ P.hW.le)

lemma back : level v qk + (m.lastPrice - (g.η+a.τ))*S.B r ≤
    z.value v - z.partialCost v (after (m.y 3)) := by
  have ext := P.after_last m.run m.parts
  have h₀ := m.trace 3
  have h₁ := h₀.out
  rw [m.ry 3 (by decide)] at h₁
  change |(z.right.site (after (m.y 3)) : ℝ)/S.W r -
    ((qk true).site (before (2*r)) : ℝ)/S.W r| ≤ _ at h₁
  have h₂ : m.y 3 < r+1*r := (m.parts.end_mem 3).2
  have h₃ : r+(1-a.e)*r ≤ m.y 3 := h₀.stop
  have hr := P.size.r_pos
  have h₄ := (a.found P.one P.order).2.2.1
  have h₅ := mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left a.pose.le (show 1 ≤ 1+c.Dc by linarith [c.two])).trans h₄) hr.le
  have eq : z.value v - z.partialCost v (after (m.y 3)) = tail v z.right (after (m.y 3)) := by
    rw [Walk.value,Walk.partialCost,
      ite_eq_right (show ¬ time (after (m.y 3)) ≤ 0 from (m.ypos 3 (by decide)).not_ge),
      full_cost m.run.right.1 v (after (m.y 3))]
    ring
  rw [eq]
  refine P.outer.middle.leave ext.1 (m.yin 3) ?_ ?_ ?_ P.size.B_pos (level v qk)
  · change |2*r - m.y 3| ≤ _
    rw [abs_of_pos (by linarith)]
    linarith
  · rw [ext.2.1,← m.ry 3 (by decide)]
    exact le_trans (m.ybound 3) (mul_le_mul_of_nonneg_right
      (by linarith [c.eq₀,c.ends]) P.hW.le)
  · rw [ext.2.1]
    exact (normalize P.hW h₁).trans (mul_le_mul_of_nonneg_right h₄ P.hW.le)

def gapCost (i j : Fin 4) := z.partialCost v (before (m.x j)) - z.partialCost v (after (m.y i))

lemma account :
    (m.incoming + m.outgoing + m.penalty - (4*a.e+2*(g.η+a.τ)))*S.B r +
      m.gapCost 0 1 + m.gapCost 1 2 + m.gapCost 2 3 ≤
      z.value v - classCost sk v J + (∑ i, σ i)*S.B r := by
  have h₀ := (m.trace 0).cost
  have h₁ := (m.trace 1).cost
  have h₂ := (m.trace 2).cost
  have h₃ := (m.trace 3).cost
  change (-σ 0 + -m.frontPrice - a.e)*S.B r ≤ _ at h₀
  change (-σ 1 + m.incoming - a.e)*S.B r ≤ _ at h₁
  change (-σ 2 + m.outgoing - a.e)*S.B r ≤ _ at h₂
  change (-σ 3 + -m.lastPrice - a.e)*S.B r ≤ _ at h₃
  unfold gapCost
  rw [Fin.sum_univ_four]
  linarith only [m.front,m.back,h₀,h₁,h₂,h₃]

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
