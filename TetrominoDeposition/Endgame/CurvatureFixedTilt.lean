/-
Le Chen. A finite interval tilt and its second derivative. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureDerivative

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}
  {F : Profile ℝ → ℝ}

lemma exp_fixed (hw : Gaussian.Walk ν d) (r : ℕ) (a z : ℝ) :
    Integrable (fun X => Real.exp (a + z * |deltaWalk r X|)) ν := by
  have hi (y : ℝ) : Integrable (fun X => Real.exp (a + y * deltaWalk r X)) ν := by
    simp only [Real.exp_add]
    exact ((delta_law hw r).integrable_comp
      (integrable_exp_mul_gaussianReal y)).const_mul _
  have hm : Measurable (deltaWalk r) :=
    (measurable_pi_apply (r : ℤ)).sub (measurable_pi_apply (-(r : ℤ)))
  refine ((hi z).add (hi (-z))).mono'
    (measurable_const.add (measurable_const.mul hm.norm)).exp.aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 (deltaWalk r X) with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma fixed_dom (hd : 0 < d) (hw : Gaussian.Walk ν d)
    (hm : Measurable F) (hf : MemLp F 2 ν) (r : ℕ) :
    Dominated ν F (fun X => deltaWalk r X/d) (fun _ => 2*r/d) := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have ma : Measurable (fun X => deltaWalk r X / (d : ℝ)) :=
    ((measurable_pi_apply (r : ℤ)).sub (measurable_pi_apply (-(r : ℤ)))).div_const _
  refine ⟨hm, ma, measurable_const, ?_⟩
  let E := fun X => Real.exp (3 * (|deltaWalk r X / (d : ℝ)| + |2 * r / (d : ℝ)|))
  have he : MemLp E 2 ν := by
    have m : Measurable E := (measurable_const.mul (ma.norm.add measurable_const)).exp
    apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    refine (exp_fixed hw r (6 * |2 * (r : ℝ) / d|) (6 / d)).congr ?_
    filter_upwards with X
    dsimp [E]
    rw [sq, ← Real.exp_add, abs_div (deltaWalk r X), abs_of_pos hp]
    congr 1
    ring
  exact hf.norm.integrable_mul (he.const_mul 2)

def fixedMean (ν : Gaussian.Law) (F : Profile ℝ → ℝ) (r : ℕ) (p : ℝ) :=
  ∫ X, F (shifted r p X) ∂ν

lemma fixed_test (hd : 0 < d) (hw : Gaussian.Walk ν d) {r : ℕ} (hr : 0 < r)
    (hm : Measurable F) (hf : MemLp F 2 ν)
    (hi : ∀ p, Integrable (fun X => F (shifted r p X)) ν) :
    (∫ X, F X * test r d X ∂ν) = (d : ℝ)^2 * deriv (deriv (fixedMean ν F r)) 0 := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := fixed_dom hd hw hm hf r
  have he : fixedMean ν F r =ᶠ[𝓝 0]
      transform ν F (fun X => deltaWalk r X/d) (fun _ => 2*r/d) := by
    have hsmall : ∀ᶠ p : ℝ in 𝓝 0, |p| < 1 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
    exact hsmall.mono fun p h' => walk_shift hd hw hr hm p (hi p) (h.integrable h'.le)
  rw [(h.second.2.congr_of_eventuallyEq he.deriv).deriv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  unfold test
  field_simp

end TetrominoDeposition.Endgame.Curvature
