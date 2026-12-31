/- Le Chen. The same incoming line index and the cost remaining for the middle. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.PriceBounds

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

lemma short_left : -(g.η₀*S.B r) ≤ m.gapCost 0 1 ∧
    |(z.position (before (m.x 1)) : ℝ) - z.position (after (m.y 0))| ≤ g.η₀*S.W r := by
  have h := m.leftJoin_spec.1
  have dur : m.leftJoin.duration ≤ E.d c.K₀ c.A₀ g.η₀*r := by
    have t₀ : -(2*r)+(1-a.e)*r ≤ m.y 0 := (m.trace 0).stop
    have t₁ : m.x 1 ≤ -r+a.e*r := (m.trace 1).start
    change m.x 1 - m.y 0 ≤ _
    linarith [mul_le_mul_of_nonneg_right a.short P.size.r_pos.le]
  have hs := (P.passes.joins.paths m.leftJoin h.1.1 (m.yin 0) (m.xin 1)
    (.inl (by rw [h.2.1]; exact m.ybound 0))).2
  have hm := (((hs.2 m.upper.1).2 _ _ (on_first h.1.1) (on_last h.1.1)
    h.1.1.2.2.1 (m.yin 0) (m.xin 1)).2 dur)
  rw [site_initial h.1.1,← History.finish,h.2.1,h.2.2] at hm
  exact ⟨m.leftJoin_spec.2 ▸ hs.1 dur,hm⟩

lemma short_right : -(g.η₀*S.B r) ≤ m.gapCost 2 3 := by
  have h := m.rightJoin_spec.1
  have dur : m.rightJoin.duration ≤ E.d c.K₀ c.A₀ g.η₀*r := by
    have t₀ : r/2+(1/2-a.e)*r ≤ m.y 2 := (m.trace 2).stop
    have t₁ : m.x 3 ≤ r+a.e*r := (m.trace 3).start
    change m.x 3 - m.y 2 ≤ _
    linarith [mul_le_mul_of_nonneg_right a.short P.size.r_pos.le]
  rw [← m.rightJoin_spec.2]
  exact (P.passes.joins.paths m.rightJoin h.1.1 (m.yin 2) (m.xin 3)
    (.inl (by rw [h.2.1]; exact m.ybound 2))).2.1 dur

lemma common : m.i = m.j := by
  have h₀ : |(z.position (after (m.y 0)) : ℝ)/S.W r - meetAt m.i| ≤ (1+c.Dc)*a.e :=
    (m.trace 0).out
  have h₁ : |(z.position (before (m.x 1)) : ℝ)/S.W r - meetAt m.j| ≤ (1+c.Dc)*a.e :=
    (m.trace 1).inp
  have h := m.short_left.2
  have ht : |(z.position (before (m.x 1)) : ℝ)/S.W r -
      (z.position (after (m.y 0)) : ℝ)/S.W r| ≤ g.η₀ := by
    rwa [← sub_div,abs_div,abs_of_pos P.hW,div_le_iff₀ P.hW]
  have he : 2*((1+c.Dc)*a.e)+g.η₀ < 2 :=
    lt_of_lt_of_le (a.found P.one P.order).2.2.2.2.2 (by linarith [f.δs_quarter])
  obtain ⟨h₂,h₃⟩ := abs_le.mp ht
  cases hi : m.i <;> cases hj : m.j <;> try rfl
  all_goals
    rw [hi] at h₀
    rw [hj] at h₁
    simp only [meetAt,Bool.cond_true,Bool.cond_false] at h₀ h₁
    exfalso
    linarith only [he,h₂,h₃,(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp h₁).1,
      (abs_le.mp h₁).2]

lemma middle_upper :
    (m.incoming + m.outgoing + m.penalty - (4*a.e+2*(g.η+a.τ)+2*g.η₀))*S.B r +
        cost v m.leftHalf + cost v m.rightHalf - z.bonus ≤
      z.value v - classCost sk v J + (∑ i, σ i)*S.B r := by
  have hm := m.account
  rw [m.middle_eq] at hm
  linarith only [hm,m.short_left.1,m.short_right]

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
