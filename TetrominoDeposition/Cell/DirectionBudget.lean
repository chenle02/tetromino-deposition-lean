module

public import TetrominoDeposition.Cell.DirectionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

/-- Constants fixed before the age and before the space. The tests use
K = 4DB and h = J/B. A single exceptional event costs at most η/32. -/
structure Budget (C c A η : ℝ) where
  D : ℝ
  J : ℝ
  H : ℝ
  Cp : 0 < C
  cp : 0 < c
  ep : 0 < η
  D1 : 1 ≤ D
  tail : C * Real.exp (-(c*D)) ≤ η/32
  first : (C + Real.exp c + 1) / (c/2) ≤ 4*D
  second : 2 * (C + Real.exp c + 1) / (c/2)^2 ≤ (4*D)^2
  J4 : 4 < J
  radius : 4*D ≤ J
  gap : 4*A*D < J/4
  Hp : 0 < H
  markov : J * (10*D+1) ≤ (η/32)*H

variable {C c A η : ℝ}

lemma allocate (hC : 0 < C) (hc : 0 < c) (he : 0 < η) (A : ℝ) :
    Nonempty (Budget C c A η) := by
  obtain ⟨D,hD⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (C / (η/32) / c)).and
      ((eventually_ge_atTop ((C + Real.exp c + 1) / (c/2))).and
        (eventually_ge_atTop (2 * (C + Real.exp c + 1) / (c/2)^2))))).exists
  rcases hD with ⟨hd,ht,hf,hs⟩
  obtain ⟨J,hJ,hJ',hJ''⟩ := ((eventually_gt_atTop (4:ℝ)).and
    ((eventually_ge_atTop (4*D)).and (eventually_gt_atTop (16*A*D)))).exists
  obtain ⟨H,hH,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_ge_atTop (J*(10*D+1)/(η/32)))).exists
  refine ⟨⟨D,J,H,hC,hc,he,hd,?_,by linarith,by nlinarith,hJ,hJ',by linarith,hH,?_⟩⟩
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm,
      ← div_le_iff₀ (by positivity : 0 < η/32)]
    exact ((div_le_iff₀ hc).mp ht).trans (by linarith [Real.add_one_le_exp (c*D)])
  · simpa only [mul_comm H] using (div_le_iff₀ (by positivity : 0 < η/32)).mp hh

namespace Budget

variable (p : Budget C c A η)

lemma dp : 0 < p.D := zero_lt_one.trans_le p.D1
lemma jp : 0 < p.J := lt_trans (by norm_num) p.J4
def loss : ℝ := max p.H (p.J * (18*p.D+1))
lemma lp : 0 < p.loss := lt_of_lt_of_le p.Hp (le_max_left _ _)

/-- The input growth is sufficient for all the domain restrictions. -/
lemma large (α : unitInterval) (ha : 0 < (α:ℝ)) (B : ℝ → ℝ) (h : Tendsto B atTop atTop)
    (t₀ : ℝ) : ∃ t₁ : ℝ, ∀ t ≥ t₁, t₀ ≤ t ∧ 0 < t ∧ 1 ≤ (α:ℝ)*t ∧ 1 ≤ B t ∧
        Real.sqrt (α:ℝ) * (p.J/B t) ≤ 1 ∧ 1 ≤ Real.sqrt (α:ℝ)*(4*p.D*B t) := by
  let d := Real.sqrt (α:ℝ)
  have hd : 0 < d := Real.sqrt_pos.2 ha
  have hd' := p.dp
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop t₀,eventually_gt_atTop 0,eventually_ge_atTop (1/(α:ℝ)),
    h.eventually (eventually_ge_atTop 1),h.eventually (eventually_ge_atTop (d*p.J)),
    h.eventually (eventually_ge_atTop (1/(d*(4*p.D))))] with t ht ht' hu hb hv hw
  refine ⟨ht,ht',?_,hb,?_,?_⟩
  · simpa only [mul_comm t] using (div_le_iff₀ ha).mp hu
  · rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le hb),one_mul]
    exact hv
  · rw [← mul_assoc, mul_comm _ (B t)]
    exact (div_le_iff₀ (by positivity : 0 < d*(4*p.D))).mp hw

end Budget

end TetrominoDeposition.Cell.Direction
