/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.RadiusPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- K/8 exceeds the exponent from the unit depth moment by one. -/
def depthCut : ℝ := 8 * (24 * Real.exp 1 + 1)

lemma depthCut_pos : 0 < depthCut := by unfold depthCut; positivity

lemma price_exp {δ z : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z) :
    intervalPrice δ z ≤ intervalPrice δ 1 * Real.exp z := by
  have he := Real.add_one_le_exp z
  unfold intervalPrice
  rw [add_mul,mul_one]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma price_tail {δ T D θ u y : ℝ} (hδ : 0 < δ) (hθ : 0 < θ)
    (ht : 8*(1+θ*(1+|u|)) ≤ T)
    (hz : depthCut ≤ 4*D/T) (hy : y ≤ (1+|u|) * (4*D/T)) :
    intervalPrice δ (4*D/T) * Real.exp (θ*y) ≤
      intervalPrice δ 1 * Real.exp (D - (24 * Real.exp 1 + 1)*T) := by
  generalize he : 4*D/T = z at *
  have hp := depthCut_pos.le.trans hz
  refine (mul_le_mul_of_nonneg_right (price_exp hδ hp) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (intervalPrice_pos hδ zero_le_one).le
  rw [Real.exp_le_exp]
  have ht' : 0 < T := lt_of_lt_of_le (by positivity) ht
  have e := (div_eq_iff ht'.ne').mp he
  unfold depthCut at hz
  linarith [mul_le_mul_of_nonneg_left hy hθ.le, mul_le_mul_of_nonneg_right ht hp,
    mul_le_mul_of_nonneg_right hz ht'.le]

end TetrominoDeposition.Cell
