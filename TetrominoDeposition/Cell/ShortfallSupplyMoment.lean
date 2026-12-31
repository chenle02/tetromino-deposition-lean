/-
Le Chen. Uniform moment inputs for line shortfall. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallSupplyTarget
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace ShortfallSupply

/-- Match the natural fourth power in the shortfall estimate. -/
lemma fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {n : ℕ} {A : ℝ} (h : Moment P Y 4 A (Real.sqrt n)) :
    Integrable (fun ω => Y ω ^ 4) P ∧ (∫ ω, Y ω ^ 4 ∂P) ≤ A * (n:ℝ)^2 := by
  have hp (x : ℝ) : |x| ^ (4:ℝ) = x ^ (4:ℕ) := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, pow_mul]
  have hs : (Real.sqrt n) ^ (4:ℝ) = (n:ℝ)^2 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  simpa only [hp, hs] using h.2

end ShortfallSupply

end TetrominoDeposition.Cell
