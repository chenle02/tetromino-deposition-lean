/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.DepthEnvelope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

def blockScore (N : Ω → Counts) (B : Ω → Marks) (side : EndFixed) (u : ℝ)
    (b : ℕ) (t : Time) (ω : Ω) : ℝ :=
  sitePeak b fun j => scoreFromZero N B side u j t ω

lemma blockScore_meas (h : Inputs μ P N B) (side : EndFixed) (u : ℝ) (b : ℕ) (t : Time) :
    AEMeasurable (blockScore N B side u b t) P :=
  (measurable_sitePeak b).comp_aemeasurable (aemeasurable_pi_iff.mpr
    fun j => (fromZero_int h side u j t).aemeasurable)

lemma weight_meas (h : Inputs μ P N B) (side : EndFixed) (u θ : ℝ) (b T : ℕ) :
    AEMeasurable (blockWeight N B side u θ b T) P := by
  let f (k : ℕ) : ℝ := 2 * ((1 + 4 * k / b : ℕ) : ℝ) + 1
  exact ((measurable_of_countable f).comp_aemeasurable (peak_meas h.1 side b T)).mul
    (Real.measurable_exp.comp_aemeasurable ((aemeasurable_const.mul
      (blockScore_meas h side u b T)).div_const T))

omit [MeasurableSpace Ω] in
lemma peak_score_bound {ω : Ω} (hn : good (N ω)) (hd : exactDepth (N ω))
    (B : Ω → Marks) (side : EndFixed) (u : ℝ) (hb : 0 < b) (T : ℕ) :
    blockScore N B side u b T ω / T ≤ (1+|u|)*peakRatio (N ω) side b T := by
  obtain ⟨j,hj,eq⟩ := sitePeak_eq hb fun j => scoreFromZero N B side u j T ω
  rw [blockScore,eq,peakRatio,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_left_comm]
  refine (score_bound hn hd).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (depth_peak_le _ _ hj T)) (by positivity)

end TetrominoDeposition.Cell
