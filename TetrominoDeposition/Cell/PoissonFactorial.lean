/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.SizeBias

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

lemma tail_step (r : Time) (k : ℕ) :
    ((k+1:ℕ):ℝ) * (poissonMeasure r).real (Ici (k+1)) ≤
      (r:ℝ) * (poissonMeasure r).real (Ici k) := by
  let f := (Ici (k+1)).indicator (fun _ => (1:ℝ≥0∞))
  have hf : (fun n => f (n+1)) = (Ici k).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext n
    simp [f,indicator]
  have he : ((k+1:ℕ):ℝ≥0∞) * poissonMeasure r (Ici (k+1)) ≤
      (r:ℝ≥0∞) * poissonMeasure r (Ici k) := by
    rw [←lintegral_indicator_const measurableSet_Ici,←one_mul (poissonMeasure r (Ici k)),
      ←lintegral_indicator_const measurableSet_Ici,←hf,←size_shift r f]
    apply lintegral_mono
    intro n
    by_cases h : k+1 ≤ n
    · simp only [f,indicator_of_mem (show n ∈ Ici (k+1) from h),mul_one]
      exact Nat.cast_le.mpr h
    · simp [f,indicator,h]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) he
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.coe_toReal] using ht

lemma poisson_factorial (r : Time) (k : ℕ) :
    (poissonMeasure r).real (Ici k) ≤ (r:ℝ)^k / k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := (tail_step r k).trans (mul_le_mul_of_nonneg_left ih r.coe_nonneg)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ']
    rw [←mul_div_assoc] at he
    have hp : 0 < ((k+1:ℕ):ℝ) := by positivity
    rw [mul_comm (↑(k+1:ℕ):ℝ),div_mul_eq_div_div]
    exact (le_div_iff₀' hp).mpr he

end TetrominoDeposition.Cell
