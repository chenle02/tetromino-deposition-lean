/-
Le Chen. A physical-time tail for the score centered at the linear speed. Book, Chapters 14
and 15.
-/
module

public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.ScoreControl

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- Apply the unit exponential moment at the actual physical age. -/
lemma depth_tail (h : Clocks P N) (s : Time) (z : ℝ) :
    P.real {ω | 24 * Real.exp 1 * (s : ℝ) + z ≤
      (scoreDepth (N ω) 0 (initialWindow s) .output : ℝ)} ≤ Real.exp (-z) := by
  have he := (full_depth h 0 (initialWindow s) .output).2.2.2.2 1
  simp only [initialWindow, NNReal.coe_zero, sub_zero, one_mul] at he
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) he.1
    (Real.exp (24 * Real.exp 1 * (s : ℝ) + z))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (24 * Real.exp 1 * (s : ℝ) + z))
  refine le_trans ?_ ((hm.trans he.2).trans_eq ?_)
  · refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le
    intro ω hw
    exact Real.exp_le_exp.mpr hw
  · rw [← Real.exp_add]
    congr 1
    ring

/-- At zero tilt the flat score and the linear center are both nonnegative.
Below the depth cutoff both lie in the same deterministic interval. -/
lemma tail (h : MarkedClocks α P N M) (s : Time) (z : ℝ) (hz : 1 ≤ z) :
    P.real {ω | z * ((4 + 96 * Real.exp 1) * (1 + (s : ℝ))) <
      |scoreFromZero N (marks ∘ M) .output 0 0 s ω -
        (s : ℝ) * velocity P N (marks ∘ M) 0|} ≤ Real.exp (-z) := by
  have hv := speed_bounds (cell_inputs h) .output 0
  rw [abs_zero, add_zero, mul_one] at hv
  have hc : 0 ≤ (s : ℝ) * velocity P N (marks ∘ M) 0 :=
    mul_nonneg s.coe_nonneg (zero_le_one.trans hv.1)
  have hb : (s : ℝ) * velocity P N (marks ∘ M) 0 ≤ (s : ℝ) * (96 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hv.2 s.coe_nonneg
  have hz' : 4 * (24 * Real.exp 1 * (s : ℝ) + z) ≤
      z * ((4 + 96 * Real.exp 1) * (1 + (s : ℝ))) := by
    linarith [mul_le_mul_of_nonneg_right hz
      (show 0 ≤ 96 * Real.exp 1 + (4 + 96 * Real.exp 1) * (s : ℝ) by positivity),
      s.coe_nonneg, Real.exp_pos 1]
  refine le_trans (real_event_le ?_) (depth_tail h.1 s z)
  filter_upwards [search_event h.1] with ω hw
  intro he
  have hn : 0 ≤ scoreFromZero N (marks ∘ M) .output 0 0 s ω :=
    lineScore_nonneg hw.1 hw.2
  have hu : scoreFromZero N (marks ∘ M) .output 0 0 s ω ≤
      4 * (scoreDepth (N ω) 0 (initialWindow s) .output : ℝ) := by
    simpa only [scoreFromZero, Function.comp_apply, abs_zero, add_zero, mul_one] using
      (score_bound (b := marks (M ω)) (z := 0) (w := initialWindow s)
        (side := .output) (u := 0) hw.1 hw.2)
  change 24 * Real.exp 1 * (s : ℝ) + z ≤ (scoreDepth (N ω) 0 (initialWindow s) .output : ℝ)
  change z * ((4 + 96 * Real.exp 1) * (1 + (s : ℝ))) <
    |scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s : ℝ) * velocity P N (marks ∘ M) 0| at he
  rcases lt_abs.mp he with hp | hp <;> linarith

end TetrominoDeposition.Cell.ScoreControl
