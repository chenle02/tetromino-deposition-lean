/-
Le Chen. Mean and variance of the total count at a fixed time. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.PoissonBounds
public import TetrominoDeposition.Cell.SizeBias
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Ring

open Graphical

private lemma poisson_first_lintegral (r : Time) :
    (∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure r) = (r : ℝ≥0∞) := by
  simpa only [mul_one, lintegral_const, measure_univ] using
    Cell.size_shift r (fun _ => 1)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {r : Time}

lemma poisson_mean (hm : Measurable N) (h : HasLaw N (poissonMeasure r) P) :
    (∫ ω, (N ω : ℝ) ∂P) = (r : ℝ) := by
  have m : Measurable (fun ω => (N ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    m.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [h.lintegral_comp (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable,
    poisson_first_lintegral, ENNReal.coe_toReal]

/-- Weighting the Poisson law by the count shifts the remaining factor
from n to n+1. This works also at rate zero. -/
lemma poisson_second_moment (hm : Measurable N) (h : HasLaw N (poissonMeasure r) P) :
    (∫ ω, (N ω : ℝ)^2 ∂P) = (r : ℝ) * ((r : ℝ) + 1) := by
  have e := Cell.size_shift r (Nat.cast : ℕ → ℝ≥0∞)
  simp only [Nat.cast_add, Nat.cast_one] at e
  rw [lintegral_add_left (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)),
    poisson_first_lintegral, lintegral_const, measure_univ, mul_one] at e
  have m : Measurable (fun ω => (N ω : ℝ)^2) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ)^2)).comp hm
  have hc (n : ℕ) : ENNReal.ofReal ((n : ℝ)^2) = (n : ℝ≥0∞) * n := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast, sq]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    m.aestronglyMeasurable]
  simp only [hc]
  rw [h.lintegral_comp (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞) * n)).aemeasurable,
    e, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
    ENNReal.coe_toReal, ENNReal.toReal_one]

lemma poisson_variance [IsProbabilityMeasure P] (hm : Measurable N)
    (h : HasLaw N (poissonMeasure r) P) :
    variance (fun ω => (N ω : ℝ)) P = (r : ℝ) := by
  rw [variance_eq_sub (poisson_memLp hm h)]
  change (∫ ω, (N ω : ℝ)^2 ∂P) - (∫ ω, (N ω : ℝ) ∂P)^2 = (r : ℝ)
  rw [poisson_second_moment hm h, poisson_mean hm h]
  ring

end TetrominoDeposition.Ring
