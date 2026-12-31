/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalReach

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

abbrev Scored := Catalogue × ScoreField

def intervalMax (side : EndFixed) (u : ℝ) (b : ℕ) (t : Time) (i : ℤ) (X : ScoreField) :=
  sitePeak b fun k => (X (column b i k) (initialWindow t) side u).1

def intervalExp (side : EndFixed) (u θ : ℝ) (b T : ℕ) (t : Time) (i : ℤ) (X : ScoreField) :=
  Real.exp (θ * intervalMax side u b t i X / T)

/-- Only charge the full exponential for an interval reachable in this block. -/
def charge (side : EndFixed) (u θ : ℝ) (b T : ℕ) (i : ℤ) (r : Scored) :=
  (reached side b T i).indicator (fun _ => intervalExp side u θ b T T 0 r.2) r.1

lemma intervalExp_meas (side : EndFixed) (u θ : ℝ) (b T : ℕ) (t : Time) (i : ℤ) :
    Measurable (intervalExp side u θ b T t i) := by
  have h : Measurable (intervalMax side u b t i) :=
    (measurable_sitePeak b).comp (Measurable.of_eval fun _ =>
      measurable_id.eval.eval.eval.eval.fst)
  unfold intervalExp
  fun_prop

lemma charge_meas (side : EndFixed) (u θ : ℝ) (b T : ℕ) (i : ℤ) :
    Measurable (charge side u θ b T i) := by
  have h : Measurable (fun r : Scored => intervalExp side u θ b T T 0 r.2) :=
    (intervalExp_meas side u θ b T T 0).comp measurable_snd
  exact h.indicator ((reached_meas side b T i).preimage measurable_fst)

lemma charge_nonneg (side : EndFixed) (u θ : ℝ) (b T : ℕ) (i : ℤ) (r : Scored) :
    0 ≤ charge side u θ b T i r :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

end TetrominoDeposition.Cell
