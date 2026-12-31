/-
Le Chen. Proof: the excess event of E:mix-10 over all suffixes of an
interval has the same probability at every output age. Up to a null set it is one measurable
set of the scores, and the joint law of the scores does not change when the clocks are
restarted.
-/
module

public import TetrominoDeposition.Mix.PathMotionTarget
public import TetrominoDeposition.Ages.SuffixSlopes
import TetrominoDeposition.Cell.RestartClosure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)
open Ages.Diagram (suffixGrid suffixGrid_bounds)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The centred score at slope u over the last p units of an interval of length r, read from the
scores that start with this interval. -/
def suffixScore (r p u : ℝ) (y : ℤ) (f : ScoreField) : ℝ :=
  X.d * (f y (X.slab (r-p) p) .output (u / X.d)).1 - X.drift * p

lemma suffixScore_meas (r p u : ℝ) (y : ℤ) : Measurable (suffixScore X r p u y) := by
  unfold suffixScore
  fun_prop

/-- The scores after the age e - r are the scores of the interval that ends at e. -/
lemma suffixScore_later {r e p : ℝ} (hre : r ≤ e) (hpr : p ≤ r) (u : ℝ) (y : ℤ) (ω : S) :
    suffixScore X r p u y
      (laterScores (X.physical (e-r)) (scores (X.N ω) (marks (X.B ω)))) =
        X.score (e-p) p u y ω := by
  have h : moveWindow (X.physical (e-r)) (X.slab (r-p) p) = X.slab (e-p) p := by
    have ha : X.physical (e-p) = X.physical (e-r) + X.physical (r-p) := by
      rw [← X.physical_add (sub_nonneg.2 hre) (sub_nonneg.2 hpr), sub_add_sub_cancel]
    apply Subtype.ext
    simp only [Diagram.slab, moveWindow, initialWindow, ha, add_assoc]
  simp only [suffixScore, laterScores, h]
  rfl

/-- Some suffix has a score above the line p g + b, at the slope l/2 or at the slope -l/2. -/
def slopeTest (r l b : ℝ) (F : Finset ℤ) : Set ScoreField :=
  {f | ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ F,
    b < suffixScore X r p (0 + l/2) y f - p * X.speed 0 - l/2 * 0 * p ∨
      b < suffixScore X r p (0 - l/2) y f - p * X.speed 0 + l/2 * 0 * p}

lemma slopeTest_meas (r l b : ℝ) (F : Finset ℤ) : MeasurableSet (slopeTest X r l b F) := by
  have h : slopeTest X r l b F = ⋃ n, ⋃ p ∈ suffixGrid r n, ⋃ y ∈ F,
      {f | b < suffixScore X r p (0 + l/2) y f - p * X.speed 0 - l/2 * 0 * p} ∪
        {f | b < suffixScore X r p (0 - l/2) y f - p * X.speed 0 + l/2 * 0 * p} := by
    ext f
    simp only [slopeTest, mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
  rw [h]
  refine MeasurableSet.iUnion fun n => Finset.measurableSet_biUnion _ fun p _ =>
    Finset.measurableSet_biUnion _ fun y _ => ?_
  exact (measurableSet_lt measurable_const
    (((suffixScore_meas X r p _ y).sub_const _).sub_const _)).union
      (measurableSet_lt measurable_const
        (((suffixScore_meas X r p _ y).sub_const _).add_const _))

/-- On regular clocks a path beats the line with a price l |x - y| / 2 exactly when the best score
at one of the two slopes beats it. -/
lemma mem_excess_iff {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {r e l : ℝ}
    (hr : 0 ≤ r) (hre : r ≤ e) (hl : 0 ≤ l) (H z : ℝ) (i j : ℤ) :
    ω ∈ X.excess 0 r l H 0 e z i j ↔
      laterScores (X.physical (e-r)) (scores (X.N ω) (marks (X.B ω))) ∈
        slopeTest X r l (z*H) (Finset.Icc i j) := by
  have hg := Diagram.suffix_slopes_grid (X := X) hn hd hr hre (Finset.Icc i j)
    0 (X.speed 0) (l/2) 0 (z*H)
  have hs : ω ∈ X.excess 0 r l H 0 e z i j ↔ ∃ p ∈ Icc 0 r, ∃ y ∈ Finset.Icc i j,
      z*H < X.score (e-p) p (0+l/2) y ω - p * X.speed 0 - l/2*0*p ∨
        z*H < X.score (e-p) p (0-l/2) y ω - p * X.speed 0 + l/2*0*p := by
    simp only [Diagram.excess, mem_ofPred_eq, Finset.mem_Icc, mem_Icc]
    refine exists_congr fun p => and_congr_right fun _ => exists_congr fun y =>
      and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, q, hq, h⟩
      exact lt_max_iff.1 (h.trans_le (hq.penalty hn hd (l/2) (X.speed 0) 0))
    · rintro (h | h)
      · obtain ⟨x, hx⟩ := Diagram.score_winner (X := X) hn hd (e-p) p (0+l/2) y
        refine ⟨x, _, hx.tilt 0, ?_⟩
        have hx' := mul_le_mul_of_nonneg_left (le_abs_self ((x:ℝ) - y)) (div_nonneg hl zero_le_two)
        rw [zero_mul, sub_zero]
        linarith
      · obtain ⟨x, hx⟩ := Diagram.score_winner (X := X) hn hd (e-p) p (0-l/2) y
        refine ⟨x, _, hx.tilt 0, ?_⟩
        have hx' := mul_le_mul_of_nonneg_left (neg_le_abs ((x:ℝ) - y)) (div_nonneg hl zero_le_two)
        rw [zero_mul, sub_zero]
        linarith
  rw [hs, hg]
  refine exists_congr fun n => exists_congr fun p => and_congr_right fun hp =>
    exists_congr fun y => and_congr_right fun _ => ?_
  have hb := suffixGrid_bounds hr hp
  rw [suffixScore_later X hre hb.2, suffixScore_later X hre hb.2]

/-- The excess event over an interval of length r has the same probability at every output age. -/
theorem excess_law {r e l : ℝ} (hr : 0 ≤ r) (hre : r ≤ e) (hl : 0 ≤ l) (H z : ℝ) (i j : ℤ) :
    X.law.real (X.excess 0 r l H 0 e z i j) = X.law.real (X.excess 0 r l H 0 r z i j) := by
  have key : ∀ e : ℝ, r ≤ e → X.law (X.excess 0 r l H 0 e z i j) =
      X.law ((fun ω => scores (X.N ω) (marks (X.B ω))) ⁻¹'
        slopeTest X r l (z*H) (Finset.Icc i j)) := by
    intro e he
    have h₁ : X.excess 0 r l H 0 e z i j =ᵐ[X.law]
        (fun ω => laterScores (X.physical (e-r)) (scores (X.N ω) (marks (X.B ω)))) ⁻¹'
          slopeTest X r l (z*H) (Finset.Icc i j) := by
      filter_upwards [search_event X.clocks.1] with ω hω
      exact mem_excess_iff X hω.1 hω.2 hr he hl H z i j
    rw [measure_congr h₁]
    have h₂ := (markedRestart.2 (cellLaw X.α) S X.law X.N (marks ∘ X.B)
      (cell_inputs X.clocks) (X.physical (e-r))).2.comp measurable_snd
    exact h₂.measure_mem_eq (slopeTest_meas X r l _ _)
  simp only [Measure.real, key e hre, key r le_rfl]

end TetrominoDeposition.Mix.PathMotion
