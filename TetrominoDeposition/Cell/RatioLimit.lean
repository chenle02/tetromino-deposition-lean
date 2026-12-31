/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.RealMeanBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

variable [IsProbabilityMeasure μ]

open scoped Topology

lemma meanRatio_limit (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (z : ℤ) :
    Tendsto (meanRatio P N B side u z) atTop (𝓝 (lineSpeed P N B side u)) := by
  let v := lineSpeed P N B side u
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) (mean_limit h side u z)
  have hi := ratio_integrable h side u z t
  have he := abs_integral_le_integral_abs (μ:=P)
    (f:=fun ω => scoreFromZero N B side u z t ω / (t:ℝ) - v)
  rw [integral_sub hi (integrable_const v),integral_const,probReal_univ,one_smul,
    integral_div] at he
  rw [Real.dist_eq]
  exact he

end TetrominoDeposition.Cell
