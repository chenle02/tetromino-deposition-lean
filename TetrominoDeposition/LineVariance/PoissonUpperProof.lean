/-
Le Chen. T:line-variance. Transfer the Poisson upper bound to the line using the common G3
input. Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.PoissonBounds
public import TetrominoDeposition.LineVariance.CountUpper.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

universe u

namespace B5

/-- The variance of the conditional mean costs at most a term tending to zero.
Time is fixed and can be zero. -/
lemma envelope_limit (t : Time) :
    Tendsto (fun i : ℕ => 239440 * (t : ℝ) + 1380^2 * (t : ℝ) / ((i + 9 : ℕ) : ℝ))
      atTop (𝓝 (239440 * (t : ℝ))) := by
  have h : Tendsto (fun i : ℕ => ((i + 9 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 9)
  simpa only [add_zero] using
    (h.const_div_atTop (1380^2 * (t : ℝ))).const_add (239440 * (t : ℝ))

lemma line_bound (hp : PoissonUpper) (hg : PoissonVarianceTransfer.{u}) :
    LineVarianceUpper.{u} := by
  intro μ _ Ω _ P _ N B h t
  have hu := le_of_tendsto_of_tendsto' (hg μ Ω P N B h t) (envelope_limit t)
    (fun i => (hp (i + 9) (by omega) μ t).2.2.2.2)
  exact hu.trans (mul_le_mul_of_nonneg_right (by norm_num) t.coe_nonneg)

end B5

/-- Only the line implication uses the transfer. -/
theorem poissonUpperSupply : PoissonUpperSupply.{u} := by
  intro hv hs
  have hp := B5.ring_bound hv hs
  exact ⟨hp, B5.line_bound hp⟩

/-- Both terms of the ring variance, with the B4 inputs discharged. -/
theorem poissonUpper : PoissonUpper :=
  B5.ring_bound countVarianceUpper countMeanStep

/-- T:line-variance(b) conditional only on G3 at the same universe. -/
theorem lineVarianceUpper (hg : PoissonVarianceTransfer.{u}) : LineVarianceUpper.{u} :=
  B5.line_bound poissonUpper hg

end TetrominoDeposition.LineVariance
