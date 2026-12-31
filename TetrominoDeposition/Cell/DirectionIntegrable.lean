module

public import TetrominoDeposition.Cell.DirectionCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time}
  {v a C c d : ℝ} {B : ℝ → ℝ}

lemma priced (hp : MarkedClocks α P N M) (hx : Exceptions P N M v B t C c)
    (hC : 0 < C) (hc : 0 < c) (hb : 0 < B t) (ha : 0 < a)
    (hd : 0 < d) (hd' : d ≤ c/2 / (5+3*a)) (τ : Bool) :
    Integrable (start N M t (a*B t) τ) P ∧
    let E := fun ω => Real.exp (d * expense N M t v (B t) a τ ω)
    Integrable E P ∧ (∫ ω, E ω ∂P) ≤ 2*C + Real.exp c + 1 := by
  let b := B t
  let f := expense N M t v b a τ
  let g := fun ω => Real.exp (d * f ω)
  have h₀ : 0 < b := hb
  have hm : Measurable f := expense_meas hp t v _ _ τ
  have hl := expense_lower N M t v a τ h₀
  have hn (ω : Ω) : 0 ≤ f ω :=
    le_trans (div_nonneg (abs_nonneg _) (sq_nonneg _)) (hl ω)
  have hg := exp_moment (show 0 < 2*C by positivity) hc
    (hm.aemeasurable.div_const (5+3*a))
    (fun ω => div_nonneg (hn ω) (by positivity))
    (fun _ hu => expense_tail hp hx hb ha τ hu)
  have hle (ω : Ω) : g ω ≤ Real.exp (c/2*(f ω/(5+3*a))) := by
    apply Real.exp_le_exp.mpr
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hd' (hn ω)
  have hi : Integrable g P := hg.1.mono' (hm.const_mul d).exp.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle ω)
  refine ⟨?_,hi,(integral_mono hi hg.1 hle).trans hg.2⟩
  refine (hi.const_mul (b^2/d)).mono' (start_meas hp t _ τ).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  change |start N M t (a*b) τ ω| ≤ b^2/d * g ω
  have hu : d * (|start N M t (a*b) τ ω| / b^2) ≤ g ω :=
    (mul_le_mul_of_nonneg_left (hl ω) hd.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos h₀)] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

end TetrominoDeposition.Cell.Direction
