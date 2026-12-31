module

public import TetrominoDeposition.Cell.Factorial
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℕ} {a : ℝ}

/-- Integrate one bounded slice at a time. The factorial absorbs
the geometric bound on the pth power, for each fixed p. -/
lemma FourTail.integrable (h : FourTail P X a) (hm : Measurable X) (p : ℕ) :
    Integrable (fun ω => (X ω : ℝ) ^ p) P := by
  have hi : ∀ k, IntegrableOn (fun ω => (X ω : ℝ)^p) (slice X k) P := by
    intro k
    have hs : MeasurableSet (slice X k) :=
      (measurable_of_countable (fun x : ℕ => x / 4) |>.comp hm) (measurableSet_singleton k)
    refine Measure.integrableOn_of_bounded (measure_ne_top _ _)
      ((measurable_of_countable (fun k : ℕ => (k:ℝ)^p)).comp hm).aestronglyMeasurable
      (M := (4:ℝ)^p * (2^p)^k) ?_
    exact (ae_restrict_mem hs).mono fun _ hω => slice_bound p k hω
  rw [← integrableOn_univ, ← slices_cover X]
  refine integrableOn_iUnion_of_summable_integral_norm hi ?_
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (h.slice_integral p) ((Real.summable_pow_div_factorial (2^p*a)).mul_left ((4:ℝ)^p))

lemma FourTail.memLp (h : FourTail P X a) (hm : Measurable X) :
    MemLp (fun ω => (X ω : ℝ)) 2 P :=
  (memLp_two_iff_integrable_sq
    ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hm).aestronglyMeasurable).mpr
      (h.integrable hm 2)

end TetrominoDeposition.Cell
