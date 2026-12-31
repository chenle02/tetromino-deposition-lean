/-
Le Chen. A stopped change of Bernoulli retention probabilities. For the fixed-fraction meeting
bound, Chapter 13. Finite trial representation.
-/
module

public import TetrominoDeposition.Cell.TrialAverage

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.Retention

variable {δ : ℝ} {x : State} {L : List Rule} {l : List Trial}

lemma change_run (δ : ℝ) (L : List Rule) (x : State) (F : State → ℝ) :
    x.density * expect δ true L x F =
      expect δ false L x (fun y => y.density * F y) := by
  induction L generalizing x with
  | nil => rfl
  | cons e L ih =>
    rw [expect_ordinary,← ih,← ih,expect_accelerated]
    cases h : active e x <;> simp only [advance,h,Bool.false_eq_true,ite_false,ite_true] <;> ring

lemma density_rule (δ : ℝ) (L : List Rule) (F : State → ℝ) :
    expect δ true L initial F = expect δ false L initial (fun y => y.density * F y) := by
  simpa only [initial,one_mul] using change_run δ L initial F

lemma density_mean (δ : ℝ) (L : List Rule) : expect δ false L initial State.density = 1 := by
  have he := (density_rule δ L (fun _ => 1)).symm
  simpa only [expect,mul_one,average_one] using he

end TetrominoDeposition.Cell.Retention
