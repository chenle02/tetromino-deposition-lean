/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.IntegerSpeed
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T : Time}

lemma score_exp_int (h : Inputs μ P N B) (side : EndFixed) (u : ℝ)
    (z : ℤ) (t : Time) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * scoreFromZero N B side u z t ω)) P := by
  have he := ((full_depth h.1 z (initialWindow t) side).2.2.2.2
    (|θ| * (4 * (1+|u|)))).1
  have m := (fromZero_int h side u z t).aemeasurable
  refine he.mono' (Real.measurable_exp.comp_aemeasurable
    (aemeasurable_const.mul m)).aestronglyMeasurable ?_
  filter_upwards [search_event h.1] with ω hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,mul_assoc]
  exact mul_le_mul (le_abs_self θ) (score_bound hw.1 hw.2)
    (lineScore_nonneg hw.1 hw.2) (abs_nonneg θ)

lemma real_event_le {s r : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ r) :
    P.real s ≤ P.real r :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

end TetrominoDeposition.Cell
