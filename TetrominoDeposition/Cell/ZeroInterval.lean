/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalRecursion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

lemma leg_initial {n : Counts} {m : Marks} {x y : ℤ} {u p : ℝ}
    (hn : good n) (hl : leg n m 0 0 x y u p) : p ≤ 0 := by
  obtain ⟨q,hq,rfl⟩ := hl
  obtain ⟨k,hk,cs,h⟩ := optimal_weight hn le_rfl
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  rw [hk,WithBot.coe_le_coe] at hq
  cases h with
  | stop _ => simpa
  | step hu => exact (hu.1.not_ge hu.2).elim

lemma interval_zero_time (h : Inputs μ P N B) (side : EndFixed) (u θ : ℝ)
    (hb : 0 < b) (T : ℕ) : intervalMean P N B side u θ b T 0 = 1 := by
  have e : ∀ᵐ ω ∂P, intervalExp side u θ b T 0 0 (sampleScores N B ω) = 1 := by
    filter_upwards [search_event h.1] with ω hw
    obtain ⟨j,hj⟩ := peak_column (sampleScores N B ω) side u 0 hb
    have hw' := winning_leg hw.1 hw.2 (B ω) (initialWindow 0) j side u
    have hz := (leg_initial hw.1 hw').antisymm (lineScore_nonneg hw.1 hw.2)
    have hg : intervalMax side u b 0 0 (sampleScores N B ω) = 0 := hj.trans hz
    simp only [intervalExp,hg,mul_zero,zero_div,Real.exp_zero]
  unfold intervalMean
  rw [integral_congr_ae e,integral_const,probReal_univ,one_smul]

end TetrominoDeposition.Cell
