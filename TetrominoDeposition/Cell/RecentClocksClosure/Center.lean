/-
Le Chen. From the physical tail to a sticky first moment at any shorter age.
-/
module

public import TetrominoDeposition.Cell.RecentClocksClosure.Units
public import TetrominoDeposition.Ages.CutMedian
public import TetrominoDeposition.Ages.TailMoment
public import TetrominoDeposition.Ages.ScoreLaw
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Recent

open Ages Graphical Endgame

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {X : Diagram Ω}

/-- The tail is taken at a common physical horizon. Its tested age can be
strictly smaller, in particular below every large-time threshold. -/
lemma fluct_le (line : LineInput.{u}) {s : Time} {q b c C : ℝ} (hc : 0 < c) (hb : 0 < b)
    (ht : ∀ z : ℝ, 1 ≤ z →
      X.law.real {ω | z * b < |FixedVariance.S X.N X.B s 0 ω - q|} ≤
        C * Real.exp (-(c*z))) :
    X.fluct ((X.α : ℝ) * s) 0 ≤ 2 * X.d * Diagram.tailMomentConstant c C * b := by
  let f := fun ω => |FixedVariance.S X.N X.B s 0 ω - q|
  have hf : Integrable f X.law :=
    ((FixedVariance.site_integrable X.clocks s 0).sub (integrable_const q)).abs
  have hu := (Diagram.tail_moments hf.aemeasurable
    (ae_of_all X.law fun ω => show 0 ≤ f ω from abs_nonneg _) hc hb
      (fun z hz => by simpa only [neg_mul] using ht z hz)).2.2.1
  let x := (X.α : ℝ) * s
  let m := X.d * q - X.drift * x
  have he (ω : Ω) : |X.score 0 x 0 0 ω - m| = X.d * f ω := by
    dsimp only [x, m, f]
    rw [score_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos X.d_pos]
  have h := Diagram.cut_mean_dist (Diagram.score_integrable (X := X) line 0 x 0 0) m
  simp only [he, integral_const_mul] at h
  refine h.trans ?_
  calc
    2 * (X.d * (∫ ω, f ω ∂X.law)) ≤ 2 * (X.d * (Diagram.tailMomentConstant c C * b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu X.d_pos.le) (by norm_num)
    _ = 2 * X.d * Diagram.tailMomentConstant c C * b := by ring

end TetrominoDeposition.Cell.Recent
