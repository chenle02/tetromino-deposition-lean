/-
Le Chen. T:sh-order, I11c. Charge a bin increment in the exponential score moment. Book,
Chapter 20. Adapts Shells.Common.PanelScore.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Supply
public import TetrominoDeposition.Shells.Common.PanelScore

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common (stepSize)
variable {Ω : Type*} [MeasurableSpace Ω]

structure Errors (D : Supply Ω) (rate c C u s : ℝ) (z : ℤ) where
  Z : ℕ → ℤ → ℤ → AxisZ → ℝ
  nonneg : ∀ (l : ℕ) i j X, 0 ≤ Z l i j X
  meas : ∀ (l : ℕ) i j, Measurable (Z l i j)
  loc : ∀ (l : ℕ) i j, (Diameter.Region.mk (u+l*s) (u+l*s+s) univ).Local (Z l i j)
  moment : ∀ (l : ℕ) i j, Integrable (fun X => Real.exp (4*c*Z l i j X)) D.μ ∧
    (∫ X, Real.exp (4*c*Z l i j X) ∂D.μ) ≤ C
  bound : ∀ᵐ ω ∂D.P, ∀ (l : ℕ) i j p,
    Free.Between D.S (u+l*s) s z i j (D.f ω) p →
    rate * (score D.pay (D.v 0) p / D.S.B s) + c * stepSize i j ≤ 4*c*Z l i j (D.f ω)

private lemma weighted_moment {μ : Measure AxisZ} [IsProbabilityMeasure μ] {V : AxisZ → ℝ}
    {c C : ℝ} {i j : ℤ} (hc : 0 < c) (hn : ∀ X, 0 ≤ V X)
    (hi : Integrable V μ) (hb : (∫ X, V X ∂μ) ≤ C * Real.exp (-c * |(i:ℝ)-j|)) :
    let Z := fun X => Real.log (1 + Real.exp (c * stepSize i j) * V X) / (4*c)
    Integrable (fun X => Real.exp (4*c*Z X)) μ ∧
      (∫ X, Real.exp (4*c*Z X) ∂μ) ≤ 1+C := by
  intro Z
  let K := Real.exp (c * stepSize i j)
  have he : (fun X => Real.exp (4*c*Z X)) = fun X => 1 + K * V X := by
    funext X
    dsimp only [Z]
    rw [mul_div_cancel₀ _ (show 4*c ≠ 0 by positivity),Real.exp_log]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.exp_pos _).le (hn _))
  rw [he]
  have hg := hi.const_mul K
  refine ⟨(integrable_const _).add hg,?_⟩
  rw [integral_add (integrable_const _) hg,integral_const,probReal_univ,
    one_smul,integral_const_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_)
  unfold stepSize
  rw [mul_left_comm,← Real.exp_add,abs_sub_comm,neg_mul,add_neg_cancel,Real.exp_zero,mul_one]

lemma errors (D : Supply Ω) :
    ∃ rate c C : ℝ, 0 < rate ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      ∀ u : ℝ, ∀ z : ℤ, Nonempty (Errors D rate c C u s z) := by
  obtain ⟨rate,c,C,hrate,hc,hC,hh⟩ := D.free
  refine ⟨rate,c,1+C,hrate,hc,by positivity,?_⟩
  filter_upwards [hh] with s hs u z
  choose V hV using fun (l : ℕ) (i j : ℤ) => hs (u+l*s) z i j
  let Z := fun l i j X => Real.log (1 + Real.exp (c*stepSize i j)*V l i j X)/(4*c)
  have hk (l i j X) := mul_nonneg (Real.exp_pos (c*stepSize i j)).le ((hV l i j).2.2.1 X)
  refine ⟨⟨Z,fun l i j X => div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
      (hk l i j X))) (by positivity),?_,?_,?_,?_⟩⟩
  · exact fun l i j => (measurable_const.add
      (measurable_const.mul (hV l i j).1)).log.div_const _
  · intro l i j X Y hx hy he
    unfold Z
    rw [(hV l i j).2.1 X Y hx hy he]
  · exact fun l i j => weighted_moment hc (hV l i j).2.2.1
      (hV l i j).2.2.2.2.1 (hV l i j).2.2.2.2.2
  have hb := ae_all_iff.mpr fun l => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    (hV l i j).2.2.2.1
  filter_upwards [hb] with ω ht l i j p hp
  have hmax := ht l i j p hp
  unfold Z
  rw [mul_div_cancel₀ _ (show 4*c ≠ 0 by positivity)]
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (hk l i j (D.f ω))),mul_comm]
  exact (mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le).trans
    (le_add_of_nonneg_left zero_le_one)

end TetrominoDeposition.Sh.A3
