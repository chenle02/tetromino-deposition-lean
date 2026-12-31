/-
Le Chen. Deterministic translation of the score field in space and time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma score_integrable (h : LineInput.{v}) (a p u : ℝ) (y : ℤ) :
    Integrable (X.score a p u y) X.law := by
  have hi := (h.2.2.2.1.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).2 y (X.slab a p) .output (u / X.d)
  exact (hi.1.const_mul X.d).sub (integrable_const (X.drift * p))

/-- A common translation for every duration, slope and site. The time
translation is deterministic and uses the full joint restart law. -/
lemma score_field_law (h : LineInput.{v}) (a : ℝ) (y : ℤ) :
    IdentDistrib (fun ω (p u : ℝ) (z : ℤ) => X.score a p u (z+y) ω)
      (fun ω (p u : ℝ) (z : ℤ) => X.score 0 p u z ω) X.law X.law := by
  let F := fun (S : ScoreField) (p u : ℝ) (z : ℤ) =>
    X.d * (S z (initialWindow (X.physical p)) .output (u / X.d)).1 - X.drift * p
  have mf : Measurable F :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      (measurable_const.mul measurable_id.eval.eval.eval.eval.fst).sub measurable_const
  have hi := cell_inputs X.clocks
  have hs := (h.2.2.2.1.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B) hi).1
  have hr := h.2.2.2.2.1.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B) hi
  have he (b : ℝ) (i : ℤ) :
      IdentDistrib (fun ω (p u : ℝ) (z : ℤ) => X.score b p u (z+i) ω)
        (fun ω => F (scores (X.N ω) (marks (X.B ω)))) X.law X.law := by
    have ms : Measurable (shift (A := Window → EndFixed → ℝ → ℝ × ℤ) i) :=
      Measurable.of_eval fun z => measurable_pi_apply (z+i)
    have ht := (hr (X.physical b)).2.comp (mf.comp (ms.comp measurable_snd))
    exact ht.trans ((hs i).comp mf)
  simpa only [add_zero] using (he a y).trans (he 0 0).symm

lemma score_law (h : LineInput.{v}) (a p u : ℝ) (y : ℤ) :
    IdentDistrib (X.score a p u y) (X.score 0 p u 0) X.law X.law := by
  have hm : Measurable (fun S : ℝ → ℝ → ℤ → ℝ => S p u 0) :=
    measurable_id.eval.eval.eval
  simpa only [comp_def, zero_add] using (X.score_field_law h a y).comp hm

end Diagram

end TetrominoDeposition.Ages
