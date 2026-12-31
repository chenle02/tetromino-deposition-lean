/-
Le Chen. The physical mean window eventually fits every fixed distance. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementLowerTarget
public import TetrominoDeposition.Cell.BandConstants
public import TetrominoDeposition.Cell.MeanBand
public import TetrominoDeposition.Cell.FixedVarianceSquare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Cell.IncrementLower

open Graphical Competition

/-- The generic second-moment inequality is applied to a genuine L² score. -/
lemma deviation_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (h : MarkedClocks α P N B) (t : Time) :
    scoreMAD P N B t 0 ^ 2 ≤ variance (scoreFromZero N (marks ∘ B) .output 0 0 t) P := by
  have hm := (score_int h t 0 0).aestronglyMeasurable
  have hi := score_exp_int (cell_inputs h) .output 0 0 t
  exact FixedVariance.dev_sq ((memLp_two_iff_integrable_sq hm).mpr
    (integrable_pow_of_integrable_exp_mul one_ne_zero (hi 1) (hi (-1)) 2))

/-- Pay for the two terms of 2 n (1 + L²) separately. The meeting
interval runs from the middle cut to the final age and lasts t/2. -/
lemma eventually_fits {δ C d : ℝ} (hδ : 0 < δ) (hd : 0 < d) (n : ℕ) :
    ∃ t₁ : ℝ, ∀ t : ℝ, t₁ ≤ t → ∀ L : ℝ, L ^ 2 ≤ C * t ^ (1 - δ) →
      (n : ℝ) * (1 + L) ^ 2 ≤ d * (t / 2) := by
  obtain ⟨u, hu⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hδ).eventually_ge_atTop (8 * (n : ℝ) * C / d))
  refine ⟨max (max 1 (8 * (n : ℝ) / d)) u, ?_⟩
  intro t ht L hL
  obtain ⟨ht₁₂, ht₃⟩ := max_le_iff.mp ht
  obtain ⟨ht₁, ht₂⟩ := max_le_iff.mp ht₁₂
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hn : 0 ≤ (n : ℝ) := by positivity
  have ha := (div_le_iff₀ hd).mp ht₂
  have hb := (div_le_iff₀ hd).mp (hu t ht₃)
  have hc : 8 * (n : ℝ) * L ^ 2 ≤ d * t := by
    calc
      _ ≤ 8 * (n : ℝ) * (C * t ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (8 * (n : ℝ) * C) * t / t ^ δ := by
        rw [Real.rpow_sub ht₀, Real.rpow_one]
        ring
      _ ≤ d * t := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos ht₀ δ)]
        exact (mul_le_mul_of_nonneg_right hb ht₀.le).trans_eq (by ring)
  have he : (1 + L) ^ 2 ≤ 2 * (1 + L ^ 2) := by nlinarith [sq_nonneg (L - 1)]
  exact (mul_le_mul_of_nonneg_left he hn).trans (by linarith)

end TetrominoDeposition.Cell.IncrementLower
