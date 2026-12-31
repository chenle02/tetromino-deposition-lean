/-
Le Chen. Three tests at zero slope in physical units. Book, Chapters 14, 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalTestScores
public import TetrominoDeposition.Ages.ScoreLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Ages Shells.Variables

namespace PhysicalTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

lemma lower (hl : LineInput.{u}) (s : Time) (y : ℤ) (K z a : ℝ) :
    X.law.real {ω | z*K < (s:ℝ) * speedV X 0 - S X 0 y s ω} =
      X.law.real {ω | z*(X.d*K) < duration X s * X.speed 0 -
        X.score a (duration X s) 0 0 ω} := by
  let E := {x : ℝ | z*(X.d*K) < duration X s * X.speed 0 - x}
  have hm : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_const.sub measurable_id)
  have hd := (X.score_law hl 0 (duration X s) 0 y).trans
    (X.score_law hl a (duration X s) 0 0).symm
  have he : {ω | z*K < (s:ℝ) * speedV X 0 - S X 0 y s ω} =
      X.score 0 (duration X s) 0 y ⁻¹' E := by
    ext ω
    change z*K < _ ↔ z*(X.d*K) < duration X s * X.speed 0 - X.score 0 (duration X s) 0 y ω
    rw [← neg_sub (X.score 0 (duration X s) 0 y ω), flat, ← mul_neg, neg_sub, mul_left_comm z, mul_lt_mul_iff_right₀ X.d_pos]
  rw [he]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq hm)

end PhysicalTest

end TetrominoDeposition.Cell
