/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.PriceParts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

def deepBudget (δ : ℝ) (T : ℕ) := intervalPrice δ 1 * (T * Real.exp (-(T:ℝ)))

lemma deep_integral (h : Clocks P N) (side : EndFixed) (hδ : 0 < δ)
    (hb : 0 < b) (hbT : b ≤ T) :
    let g ω := deepCost δ T (peakDepth (N ω) side b T)
    Integrable g P ∧ (∫ ω, g ω ∂P) ≤ deepBudget δ T := by
  obtain ⟨hi,he⟩ := peak_moment h side hb T
  simp only [deepCost, Real.exp_sub]
  have hi' := hi.div_const (Real.exp ((24 * Real.exp 1 + 1)*T))
  refine ⟨hi'.const_mul _,?_⟩
  rw [integral_const_mul,integral_div]
  apply mul_le_mul_of_nonneg_left _ (intervalPrice_pos hδ zero_le_one).le
  have h' := he.trans (mul_le_mul_of_nonneg_right
    (show (b:ℝ) ≤ T by exact_mod_cast hbT) (Real.exp_pos _).le)
  refine (div_le_div_of_nonneg_right h' (Real.exp_pos _).le).trans_eq ?_
  rw [mul_div_assoc,← Real.exp_sub]
  congr 2
  ring

open scoped Topology in
lemma deep_limit (δ : ℝ) : Tendsto (deepBudget δ) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1
    zero_lt_one).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold deepBudget
  simpa only [comp_def,Real.rpow_one,neg_mul,one_mul,mul_zero]
    using ht.const_mul (intervalPrice δ 1)

end TetrominoDeposition.Cell
