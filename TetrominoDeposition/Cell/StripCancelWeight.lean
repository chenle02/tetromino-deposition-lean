/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G J L D : Ω → ℝ} {E : Set Ω} {B : ℝ}

lemma strip_weight_bound {g v l h w : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hl : 0 ≤ l) (he : l ≤ 2*h) (hg : |g| ≤ 2*B*v + 4*B*l) :
    |w*g| ≤ 2*B*w*v + 8*B*h := by
  rw [abs_mul,abs_of_nonneg hw]
  calc
    _ ≤ w * (2*B*v + 4*B*l) := mul_le_mul_of_nonneg_left hg hw
    _ = 2*B*w*v + 4*B*(w*l) := by ring
    _ ≤ 2*B*w*v + 4*B*(2*h) := by
      have ht := (mul_le_of_le_one_left hl hw').trans he
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = _ := by ring

end Chord

end TetrominoDeposition.Cell
