/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

/-- Cover the small thresholds by an absolute bound of two. -/
lemma rescale {R L C c z : ℝ} (hL : 0 < L) (hc : 0 < c) (hr : R ≤ 2)
    (he : L ≤ z → R ≤ C * Real.exp (-(c*(z/L)))) :
    R ≤ max C (2 * Real.exp c) * Real.exp (-(c/L*z)) := by
  rcases le_total L z with h|h
  · rw [show c/L*z = c*(z/L) by ring]
    exact (he h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hb : c/L*z ≤ c := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left h hc.le)
    have he' : 1 ≤ Real.exp c * Real.exp (-(c/L*z)) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith
    calc
      R ≤ 2 := hr
      _ ≤ 2 * (Real.exp c * Real.exp (-(c/L*z))) := le_mul_of_one_le_right (by norm_num) he'
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {t s : Time} {v h K z c C : ℝ}

lemma risk_two (v : ℝ) (s : Time) (y : ℤ) (a b : ℝ) :
    flatRisk P N M v s y a b ≤ 2 := by
  unfold flatRisk
  exact (add_le_add measureReal_le_one measureReal_le_one).trans_eq (by norm_num)

lemma risk_mono {y : ℤ} {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    flatRisk P N M v s y a' b' ≤ flatRisk P N M v s y a b := by
  refine add_le_add (measureReal_mono ?_) (measureReal_mono ?_)
  · exact fun _ h₁ => ha.trans_lt h₁
  · rintro ω ⟨p,hp,he,h₁⟩
    exact ⟨p,hp,he,fun h₂ => h₁ (le_trans h₂ hb)⟩

end FixedTails

end TetrominoDeposition.Cell
