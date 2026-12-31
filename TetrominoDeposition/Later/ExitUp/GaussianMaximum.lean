/- Le Chen. T:exit-up, Chapter 12. The winning-coordinate argument reduces the integral to
two normal tails. The statement is `GaussianMaximum`. -/
module

public import TetrominoDeposition.Later.ExitUp.SplitTarget
import TetrominoDeposition.Later.ExitUp.Gaussian.Winners
import TetrominoDeposition.Later.ExitUp.Gaussian.Tails
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Later.Crossover.Parts

/-- For three independent standard normals the square of the maximum
has expectation 1 + √3/(2π). -/
theorem gaussianMaximum : GaussianMaximum := by
  let γ := gaussianReal 0 1
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hi := Gaussian.excess_integrable
  have hw := Gaussian.tail_integrable hi
  simp_rw [Gaussian.excess_tail] at hw
  have pair := Gaussian.pair_integral hw
  simp_rw [Gaussian.weighted_tail hw] at pair
  rw [integral_div] at pair
  obtain ⟨hm, triple⟩ := Gaussian.triple_integral hi
  simp_rw [Gaussian.excess_tail] at triple
  have hs : Integrable (fun p : ℝ × ℝ × ℝ => (max p.1 (max p.2.1 p.2.2)) ^ 2)
      (γ.prod (γ.prod γ)) := by
    exact (hm.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun _ => sub_add_cancel _ _)
  refine ⟨hs, ?_⟩
  rw [integral_sub hs (integrable_const _), integral_const, probReal_univ, one_smul] at triple
  rw [triple, pair, ← Gaussian.three_density_square]
  ring

end TetrominoDeposition.Later.Crossover.Parts
