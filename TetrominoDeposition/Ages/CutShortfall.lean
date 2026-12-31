/-
Le Chen. The lower error on the longer part of the second cut. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutCopies
public import TetrominoDeposition.Ages.ScoreInput
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u θ cap T P r l D ξ a c C M H k K γ A B t p τ b z β s d ε Q : ℝ}

lemma cut_shortfall (h : LineInput.{v}) (hb : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (ht : 0 ≤ t) (s : ℝ) (hz : 0 < z) :
    X.law.real {ω | X.score s t u 0 ω < X.mean t u - z} ≤ X.fluct t u / z := by
  have he : X.law.real {ω | X.score s t u 0 ω < X.mean t u - z} =
      X.law.real {ω | X.score 0 t u 0 ω < X.mean t u - z} :=
    congrArg ENNReal.toReal ((X.score_law h s t u 0).measure_mem_eq (measurableSet_Iio (a := _)))
  have hi := ((hb.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 t ht).1
  have hi' : Integrable (fun ω => |X.score 0 t u 0 ω - X.mean t u|) X.law :=
    (hi.sub (integrable_const _)).abs
  rw [he,le_div_iff₀' hz]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hz.le)
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi' z)
  intro ω hω
  change X.score 0 t u 0 ω < X.mean t u - z at hω
  exact le_trans (by linarith only [hω]) (neg_le_abs (X.score 0 t u 0 ω-X.mean t u))

end Diagram

end TetrominoDeposition.Ages
