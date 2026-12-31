/-
Uniform mean bias and second-difference bias bounds for sticky scores from `uniformScore`
(unit F1, already proved, with standard axioms). Constants depend on the slope band bound
`U` alone, never on the fraction `α`.
-/
module

public import TetrominoDeposition.Mix.ScoreBias

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages (Diagram)

lemma uniform_mean_bias (U : ℝ) (hU0 : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u : ℝ), |u| ≤ U →
      ∀ s : ℝ, 1 ≤ s → 0 ≤ s * X.speed u - X.mean s u ∧
        s * X.speed u - X.mean s u ≤ C * Real.sqrt (s * Real.log (2 + s)) := by
  obtain ⟨C, hC, h⟩ := uniformScore U hU0
  refine ⟨C, hC, fun S _ X u hu s hs => ?_⟩
  have hx := h S X
  dsimp only at hx
  obtain ⟨_, _, _, hle, hbias⟩ := hx.2.1 u hu
  exact ⟨sub_nonneg.mpr (hle s (zero_le_one.trans hs)), hbias s hs⟩

lemma uniform_mean_second_diff (U : ℝ) (hU0 : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u : ℝ), |u| ≤ U →
      ∀ t : ℝ, 1 ≤ t → |X.mean (t + t) u - 2 * X.mean t u| ≤
        4 * C * Real.sqrt ((1 + (t + t)) * Real.log (2 + (t + t))) := by
  obtain ⟨C, hC, h⟩ := uniform_mean_bias U hU0
  refine ⟨C, hC, fun S _ X u hu t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨h1a, h1b⟩ := h S X u hu t ht
  have ht2 : (1 : ℝ) ≤ t + t := by linarith
  obtain ⟨h2a, h2b⟩ := h S X u hu (t + t) ht2
  have hlogt : Real.log (2 + t) ≤ Real.log (2 + (t + t)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have hlog20 : 0 ≤ Real.log (2 + (t + t)) := Real.log_nonneg (by linarith)
  have hsq1 : t * Real.log (2 + t) ≤ (1 + (t + t)) * Real.log (2 + (t + t)) := by
    have h1 : t * Real.log (2 + t) ≤ (1 + (t + t)) * Real.log (2 + t) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0
    have h2 : (1 + (t + t)) * Real.log (2 + t) ≤ (1 + (t + t)) * Real.log (2 + (t + t)) :=
      mul_le_mul_of_nonneg_left hlogt (by linarith)
    exact h1.trans h2
  have hsq2 : (t + t) * Real.log (2 + (t + t)) ≤ (1 + (t + t)) * Real.log (2 + (t + t)) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog20
  have hmul1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq1) hC.le
  have hmul2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq2) hC.le
  have heq : X.mean (t + t) u - 2 * X.mean t u =
      2 * (t * X.speed u - X.mean t u) - ((t + t) * X.speed u - X.mean (t + t) u) := by ring
  rw [heq]
  rw [abs_le]
  constructor <;> linarith

end TetrominoDeposition.Mix
