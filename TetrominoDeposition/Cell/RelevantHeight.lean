/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.RelevantDistance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma relevant_height (hP : P.Valid) (hd : P.δ ≤ 1/10000) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (ht : 1 ≤ T) (hu : Relevant P v a w T r) :
    heightScale P v a w T r ≤ T^((501:ℝ)/1000) := by
  obtain ⟨hw,h₁,hr,h₂⟩ := hu
  have hp := zero_lt_one.trans_le ht
  have hε : 1/(1-P.ε) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [hP.room,hP.hδ])]
    linarith [hP.room,hP.hδ]
  have hm := (root_multiplier (envelope_controlled hP hv he hw ht) le_rfl hr).2
  rw [mul_one] at hm
  have h₃ := (Real.rpow_le_rpow_of_exponent_le hr hε).trans
    (Real.rpow_le_rpow (zero_le_one.trans hr) h₂ (by norm_num))
  rw [← Real.rpow_mul hp.le] at h₃
  have h₄ := zero_le_one.trans (scale_solution hP hv he hw ht (r:=1) le_rfl).1
  refine (hm.trans (mul_le_mul h₃ h₁ h₄ (by positivity))).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

end Chord

end TetrominoDeposition.Cell
