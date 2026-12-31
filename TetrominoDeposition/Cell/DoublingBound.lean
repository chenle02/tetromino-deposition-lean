/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.BiasScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

lemma doubling_bound {x : ℝ} (hd : 0 < D) (t : Time)
    (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1/(2*D) →
      Real.exp (θ*x) ≤ (2*(96*Real.exp 1*t)+1)*Real.exp (D^2*θ^2*t)) :
    x ≤ 24*D*biasScale t := by
  let θ := biasScale t / ((1+(t:ℝ))*(2*D))
  have hs := biasScale_pos t
  have hp : 0 < θ := by unfold θ; positivity
  have he : θ ≤ 1/(2*D) := by
    unfold θ
    field_simp
    exact biasScale_le t
  have hi := Real.log_le_log (Real.exp_pos _) (h θ hp.le he)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_exp] at hi
  have h₁ : θ*((1+(t:ℝ))*(2*D)) = biasScale t := div_mul_cancel₀ _ (by positivity)
  have h₂ : 2*D*θ*biasScale t = Real.log (2+(t:ℝ)) := by
    apply mul_left_cancel₀ (show 1+(t:ℝ) ≠ 0 by positivity)
    rw [← biasScale_square]
    linarith only [congrArg (fun y => y*biasScale t) h₁]
  have h₃ : D^2*θ^2*(t:ℝ) ≤ D*θ*biasScale t := by
    nlinarith only [congrArg (fun y => D*θ*y) h₁,
      show 0 ≤ D*θ*biasScale t by positivity,show 0 ≤ D^2*θ^2 by positivity]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hi,h₂,h₃,join_count_log t.coe_nonneg,show 0 ≤ D*θ*biasScale t by positivity]

end TetrominoDeposition.Cell
