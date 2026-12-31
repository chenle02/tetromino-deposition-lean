/-
Le Chen. Reconstructing a pinned profile from its integer increments. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Gaussian

open Graphical

/-- The increment labelled i runs from i to i+1. -/
def stepRecord (X : Profile ℝ) (i : ℤ) := X (i+1) - X i

/-- The left half of the walk is read backwards from zero. -/
def pinSteps (z : Profile ℝ) (i : ℤ) :=
  (∑ j ∈ Finset.Ico 0 i, z j) - ∑ j ∈ Finset.Ico i 0, z j

lemma stepRecord_meas : Measurable stepRecord :=
  Measurable.of_eval fun i => (measurable_pi_apply (i+1)).sub (measurable_pi_apply i)

lemma pinSteps_meas : Measurable pinSteps := by
  have ms (s : Finset ℤ) : Measurable (fun z : Profile ℝ => ∑ j ∈ s, z j) :=
    Finset.measurable_fun_sum s (f := fun j (z : Profile ℝ) => z j)
      (fun j _ => measurable_pi_apply j)
  exact Measurable.of_eval fun i => (ms (Finset.Ico 0 i)).sub (ms (Finset.Ico i 0))

lemma pinSteps_zero (z : Profile ℝ) : pinSteps z 0 = 0 := by
  exact sub_self _

lemma pinSteps_step (z : Profile ℝ) (i : ℤ) : pinSteps z (i+1) - pinSteps z i = z i := by
  unfold pinSteps
  rcases lt_or_ge i 0 with hi|hi
  · have he : Finset.Ico i 0 = insert i (Finset.Ico (i+1) 0) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hn : i ∉ Finset.Ico (i+1) 0 := by
      rw [Finset.mem_Ico]
      omega
    rw [Finset.Ico_eq_empty_of_le (show i+1 ≤ 0 by omega),
      Finset.Ico_eq_empty_of_le hi.le, he, Finset.sum_insert hn]
    abel
  · have he : Finset.Ico 0 (i+1) = insert i (Finset.Ico 0 i) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [Finset.Ico_eq_empty_of_le (show 0 ≤ i+1 by omega),
      Finset.Ico_eq_empty_of_le hi, he, Finset.sum_insert Finset.right_notMem_Ico]
    abel

lemma stepRecord_pinSteps : stepRecord ∘ pinSteps = id :=
  funext fun z => funext fun i => pinSteps_step z i

end TetrominoDeposition.Gaussian
