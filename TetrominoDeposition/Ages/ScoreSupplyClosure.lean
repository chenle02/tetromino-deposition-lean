/-
Le Chen. Uniform score bounds for the fixed-fraction tests. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreSupplyConstants

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

open Cell ScoreSupply

universe v

/-- At a fixed positive fraction and band, use one pair of constants
for all diagrams, including all nonnegative durations in the search bound. -/
theorem scoreBoundsSupply : ScoreBoundsSupply.{v} := by
  intro α hα a ha
  let d := Real.sqrt (α:ℝ)
  let b := d * ((1 - (α:ℝ)) / (α:ℝ))
  let K := gainBound α ((a+1)/d)
  have hd : 0 < d := Real.sqrt_pos.mpr hα
  have ha' := ha.1
  have hk : 0 < K := zero_lt_one.trans_le (gainBound_ge α (by positivity))
  let c := min (1/2 : ℝ) (1/(4*K^2))
  let C := max (max 1 (2 * (rate α + |b|))) (max (2*K/d) (4*K*Real.exp 1))
  have hC : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  refine ⟨c, C, by unfold c; positivity, zero_lt_one.trans_le hC, ?_⟩
  intro Ω _ X hx
  subst α
  exact bounds X (min_le_left _ _) hC (le_max_of_le_left (le_max_right _ _))
    (min_le_right _ _) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))

end TetrominoDeposition.Ages
