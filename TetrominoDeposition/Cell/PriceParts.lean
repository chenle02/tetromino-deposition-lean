/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.PriceTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def baseCost (δ θ v : ℝ) := intervalPrice δ depthCut * Real.exp (θ*v)
def highCost (δ θ u : ℝ) := baseCost δ θ ((1+|u|)*depthCut)
def deepCost (δ : ℝ) (T : ℕ) (D : ℕ) :=
  intervalPrice δ 1 * Real.exp ((D:ℝ) - (24 * Real.exp 1 + 1)*T)

lemma baseCost_pos {δ : ℝ} (hδ : 0 < δ) (θ v : ℝ) : 0 < baseCost δ θ v :=
  mul_pos (intervalPrice_pos hδ depthCut_pos.le) (Real.exp_pos _)

lemma price_parts {δ θ u v : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) {T D : ℕ}
    (ht : 8*(1+θ*(1+|u|)) ≤ (T : ℝ)) {Ω : Type*} (Y : Ω → ℝ) (ω : Ω)
    (hy : Y ω / T ≤ (1+|u|) * (4*(D:ℝ)/T)) :
    intervalPrice δ (4*(D:ℝ)/T) * Real.exp (θ*(Y ω/T)) ≤ baseCost δ θ v +
      {x | v*T < Y x}.indicator (fun _ => highCost δ θ u) ω + deepCost δ T D := by
  have hp := (baseCost_pos hδ θ v).le
  have hq : 0 ≤ highCost δ θ u := (baseCost_pos hδ θ _).le
  have hf : 0 ≤ deepCost δ T D :=
    mul_nonneg (intervalPrice_pos hδ zero_le_one).le (Real.exp_pos _).le
  by_cases hz : depthCut ≤ 4*(D:ℝ)/T
  · exact (price_tail hδ hθ ht hz hy).trans
      (le_add_of_nonneg_left (add_nonneg hp (indicator_nonneg (fun _ _ => hq) _)))
  refine le_add_of_le_of_nonneg ?_ hf
  have hz' := le_of_not_ge hz
  have h (w : ℝ) (hw : Y ω / T ≤ w) :
      intervalPrice δ (4*(D:ℝ)/T) * Real.exp (θ*(Y ω/T)) ≤ baseCost δ θ w :=
    mul_le_mul (intervalPrice_mono hδ hz')
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hθ.le))
      (Real.exp_pos _).le (intervalPrice_pos hδ depthCut_pos.le).le
  by_cases e : ω ∈ {x | v*T < Y x}
  · rw [indicator_of_mem e]
    exact le_add_of_nonneg_of_le hp (h _ (hy.trans (mul_le_mul_of_nonneg_left hz' (by positivity))))
  · rw [indicator_of_notMem e,add_zero]
    exact h _ ((div_le_iff₀ (lt_of_lt_of_le (by positivity) ht)).mpr (le_of_not_gt e))

end TetrominoDeposition.Cell
