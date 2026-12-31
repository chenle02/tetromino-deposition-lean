/-
Le Chen. Combining the tilt, fluctuation and search estimates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyMoment
public import TetrominoDeposition.Ages.ScoreSupplySearch
public import TetrominoDeposition.Ages.ScoreSupplyVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages.ScoreSupply

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {p s t a u D z : ℝ}

lemma bounds (X : Diagram Ω) {c C : ℝ}
    (hc : c ≤ 1/2) (hC : 1 ≤ C) (hr : 2 * (rate X.α + |X.drift|) ≤ C)
    (ht : c ≤ 1 / (4 * gainBound X.α ((a+1)/X.d) ^ 2))
    (hs : 2 * gainBound X.α ((a+1)/X.d) / X.d ≤ C)
    (hl : 4 * gainBound X.α ((a+1)/X.d) * Real.exp 1 ≤ C) :
    X.ScoreBounds a c C := by
  refine ⟨?_, fun _ hp _ hz => search_tail X hc hC hr hp hz⟩
  intro u hu
  have hv := div_le_div_of_nonneg_right hu X.d_pos.le
  rw [← abs_of_pos X.d_pos] at hv
  rw [← abs_div, abs_of_pos X.d_pos] at hv
  have hvel := speed X u
  refine ⟨fun p hp => ⟨score_int X p u, hvel.1 p hp, ?_⟩, fluct_cont X hv, hvel.2, ?_⟩
  · rcases le_total p 1 with h | h
    · exact (short_fluct X hv hp h).trans (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg p))
    · exact (long_fluct X hv h).trans (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg p))
  · intro p hp z hz
    refine (strict_tail X hv hp hz).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ht)
        (le_min (div_nonneg (sq_nonneg _) hp.le) hz))) (by norm_num)

end TetrominoDeposition.Ages.ScoreSupply
