/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.RareLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

lemma singleTerm_deriv (k m d : ℝ) :
    HasDerivAt (singleTerm k m d) d 0 := by
  have hr := (hasDerivAt_id' (0:ℝ))
  have he := ((hr.const_mul (-k)).exp).mul ((hr.mul_const (d+k*m)).const_add m)
  simp only [mul_zero,Real.exp_zero,mul_one,one_mul,zero_mul,add_zero] at he
  rw [show -k*m + (d+k*m) = d by ring] at he
  exact he

lemma right_increment {W R : ℝ → ℝ} {t k d : ℝ}
    (he : ∀ r > 0, W (t+r) = R r + singleTerm k (W t) d r)
    (hr : Tendsto (fun r => R r / r) (𝓝[>] 0) (𝓝 0)) :
    HasDerivWithinAt W d (Ici t) t := by
  have ha := (singleTerm_deriv k (W t) d).tendsto_slope_zero_right
  have ht := hr.add ha
  rw [zero_add] at ht
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)]
  have heq : map (fun r => t+r) (𝓝[>] 0) = 𝓝[>] t := by
    rw [map_add_left_nhdsGT,add_zero]
  rw [← heq,tendsto_map'_iff]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hp
  rw [comp_apply,slope_def_field,he r hp,add_sub_cancel_left,zero_add,smul_eq_mul,
    show singleTerm k (W t) d 0 = W t by simp [singleTerm]]
  ring

end TetrominoDeposition.Cell
