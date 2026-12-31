/- Le Chen. Upper costs for the two short joins and the two middle pieces. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Pieces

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

lemma join_sites : nearSite (c.K₁*S.W r) (z.position (after (m.y 0))) ∧
    nearSite (c.K₁*S.W r) (z.position (after (m.y 2))) := by
  have h : 1+(1+c.Dc)*a.e ≤ c.K₁ := by
    linarith [P.extra,a.apart,f.δs_quarter]
  have h' := mul_le_mul_of_nonneg_right h P.hW.le
  exact ⟨le_trans (site_of P.hW (m.trace 0).out (meetAt_abs m.i).le) h',
    le_trans (site_of P.hW (m.trace 2).out (show |(0 : ℝ)| ≤ 1 by norm_num)) h'⟩

lemma low : -(E.bound c.K₁ 1*S.B r) ≤ cost v m.leftJoin ∧
    -(E.bound c.K₁ 1*S.B r) ≤ cost v m.rightJoin ∧
    -(E.bound c.K₀ 1*S.B r) ≤ cost v m.leftHalf ∧
    -(E.bound c.K₀ 1*S.B r) ≤ cost v m.rightHalf := by
  have ho := P.passes.offsets.paths
  have hb := P.passes.between.paths
  have hn := at_zero P.size.r_pos
  exact ⟨(ho _ m.leftJoin_spec.1.1.1 (m.yin 0) (m.xin 1)
      (.inl (by rw [m.leftJoin_spec.1.2.1]; exact m.join_sites.1))).1,
    (ho _ m.rightJoin_spec.1.1.1 (m.yin 2) (m.xin 3)
      (.inl (by rw [m.rightJoin_spec.1.2.1]; exact m.join_sites.2))).1,
    (hb _ m.leftHalf_spec.1.1 (m.yin 1) hn
      (.inl (by rw [m.leftHalf_spec.2.1]; exact m.ybound 1))).1,
    (hb _ m.rightHalf_spec.1.1 hn (m.xin 2)
      (.inr (by rw [m.rightHalf_spec.2.2]; exact m.xbound 2))).1⟩

lemma sum_upper : cost v m.leftJoin + cost v m.rightJoin +
    cost v m.leftHalf + cost v m.rightHalf ≤ (3+2*c.Dc)*S.B r := by
  have h := m.account
  rw [← m.leftJoin_spec.2,← m.rightJoin_spec.2,m.middle_eq] at h
  obtain ⟨h₁,h₂⟩ := P.inner.offsets P.size P.one P.order m.j
  change |m.incoming| ≤ c.Dc at h₁
  change |m.outgoing| ≤ c.Dc at h₂
  have hk : 0 ≤ m.penalty := by
    have hξ := P.outer.small.small.1
    unfold penalty
    split <;> linarith [a.posτ]
  have he : -2*c.Dc-1 ≤ m.incoming + m.outgoing + m.penalty - (4*a.e+2*(g.η+a.τ)) := by
    linarith [g.small,g.seven,a.slack,a.tiny,P.order,P.one,(abs_le.mp h₁).1,(abs_le.mp h₂).1]
  linarith only [mul_le_mul_of_nonneg_right he P.size.B_pos.le, h, m.val, m.run.bonus,P.hB]

lemma upper : cost v m.leftJoin ≤ c.A₀*S.B r ∧ cost v m.rightJoin ≤ c.A₀*S.B r ∧
    cost v m.leftHalf ≤ c.A₀*S.B r ∧ cost v m.rightHalf ≤ c.A₀*S.B r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := m.low
  have hδ := E.one_le c.one₁ (le_refl (1:ℝ))
  have hδ' := E.one_le c.K₀_one (le_refl (1:ℝ))
  have h₅ := mul_le_mul_of_nonneg_right
    (show 3+2*c.Dc+2*E.bound c.K₁ 1+2*E.bound c.K₀ 1 ≤ c.A₀ by
      linarith [c.cost₀,c.offsets]) P.size.B_pos.le
  have h₆ := mul_pos (zero_lt_one.trans_le hδ) P.size.B_pos
  have h₇ := mul_pos (zero_lt_one.trans_le hδ') P.size.B_pos
  have h₈ := m.sum_upper
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

def Bounded (p : History) :=
  Controlled p v (8*r) (c.L₀*S.W r) (c.L₀*S.B r) (E.d c.K₀ c.A₀ g.η₀*r) (g.η₀*S.W r)

lemma controlled :
    Bounded (g := g) (S := S) (r := r) (v := v) m.leftHalf ∧
    Bounded (g := g) (S := S) (r := r) (v := v) m.rightHalf := by
  have hp := P.passes.joins.paths
  have hn := at_zero P.size.r_pos
  exact ⟨(hp _ m.leftHalf_spec.1.1 (m.yin 1) hn
      (.inl (by rw [m.leftHalf_spec.2.1]; exact m.ybound 1))).2.2 m.upper.2.2.1,
    (hp _ m.rightHalf_spec.1.1 hn (m.xin 2)
      (.inr (by rw [m.rightHalf_spec.2.2]; exact m.xbound 2))).2.2 m.upper.2.2.2⟩

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
