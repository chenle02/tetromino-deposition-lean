/-
Le Chen. Reflection of affine scores and equality of the two laws at zero tilt. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Reflection reverses the site and slope together, leaving the slab unchanged. -/
lemma score_field_reflect (h : LineInput.{v}) (a : ℝ) :
    IdentDistrib (fun ω (p u : ℝ) (y : ℤ) => X.score a p (-u) (-y) ω)
      (fun ω (p u : ℝ) (y : ℤ) => X.score a p u y ω) X.law X.law := by
  let F := fun (S : ScoreField) (p u : ℝ) (y : ℤ) =>
    X.d * (S y (X.slab a p) .output (u / X.d)).1 - X.drift * p
  have mf : Measurable F :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      (measurable_const.mul measurable_id.eval.eval.eval.eval.fst).sub measurable_const
  have he : (fun ω (p u : ℝ) (y : ℤ) => X.score a p (-u) (-y) ω) =
      fun ω => F (scores (reflectCounts (X.N ω)) (marks (reflectBits (X.B ω)))) := by
    funext ω p u y
    dsimp only [F, scores, score]
    rw [(h.2.2.1.2.1 (X.N ω) (X.B ω) (X.slab a p)).2, neg_div]
  rw [he]
  exact (one_cell_field X.clocks).comp mf

lemma score_reflect (h : LineInput.{v}) (p l : ℝ) :
    IdentDistrib (X.score 0 p (-l) 0) (X.score 0 p l 0) X.law X.law := by
  have hm : Measurable (fun S : ℝ → ℝ → ℤ → ℝ => S p l 0) :=
    measurable_id.eval.eval.eval
  simpa only [comp_def, neg_zero] using (X.score_field_reflect h 0).comp hm

end Diagram

end TetrominoDeposition.Ages
