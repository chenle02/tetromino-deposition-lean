/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.EqualSlices
public import TetrominoDeposition.Cell.GridLog

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {j : ℤ} {r k : ℕ}

lemma log_payment {D l : ℝ} (hl : 1 ≤ l) (hd : 0 < D)
    (hk : (k:ℝ) ≤ D*l) (hT : 2 ≤ T) (α : unitInterval) :
    Real.exp (-1) / (4*(D+2)^2) * (α:ℝ) / l^2 ≤ pairFactor α (sliceWidth T) k := by
  have hp : 0 < l := by linarith
  have ha := α.property.1
  obtain ⟨hs,ht⟩ := slice_width hT
  have h₁ : (sliceWidth T:ℝ) ≤ 1 := by exact_mod_cast ht
  have hx : Real.exp (-1) ≤ Real.exp (-(sliceWidth T:ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hy : 1 / 4 ≤ (sliceWidth T:ℝ)^2 := by nlinarith
  have hq : ((k:ℝ)+1)*((k:ℝ)+2) ≤ ((D+2)*l)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  calc
    _ = Real.exp (-1) * (1/4) * (α:ℝ) / ((D+2)*l)^2 := by field_simp
    _ ≤ _ := div_le_div₀ (mul_nonneg (by positivity) ha) (mul_le_mul_of_nonneg_right
      (mul_le_mul hx hy (by norm_num) (by positivity)) ha) (by positivity) hq

end Competition

end TetrominoDeposition.Cell
