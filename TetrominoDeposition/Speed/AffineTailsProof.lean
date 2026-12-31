/-
Le Chen. Unit (iii) AffineTails conditional proof: combines the first conjunct
`AffineTails.first_conj_of_hn` and the second conjunct
`AffineTails.second_conj_of_hn` (each conditional on `hn : NearbySlopes`) with
`C = max C₁ C₂`, `c = min c₁ c₂`, `T₀ = max T₀₁ T₀₂`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.FirstConj
public import TetrominoDeposition.Speed.AffineTails.LTSecondConj

@[expose] public section
noncomputable section

open MeasureTheory
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed

theorem affineTails_of (hn : NearbySlopes.{v}) : AffineTails.{v} := by
  intro α hα u ν h hh hle
  obtain ⟨C₁, c₁, T₀₁, hC₁, hc₁, hT₀₁, h1⟩ :=
    AffineTails.first_conj_of_hn hn α hα u ν h hh hle
  obtain ⟨C₂, c₂, T₀₂, hC₂, hc₂, hT₀₂, h2⟩ :=
    AffineTails.second_conj_of_hn hn α hα u ν h hh hle
  have hCmax : (0 : ℝ) ≤ max C₁ C₂ := le_trans hC₁.le (le_max_left _ _)
  have hCmax0 : (0 : ℝ) < max C₁ C₂ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨max C₁ C₂, min c₁ c₂, max T₀₁ T₀₂, hCmax0, lt_min hc₁ hc₂,
    le_trans hT₀₁ (le_max_left _ _), ?_⟩
  intro S _instMS P _instP N B hM hvel T hT s hs
  dsimp only
  have hT1 : T₀₁ ≤ T := le_trans (le_max_left T₀₁ T₀₂) hT
  have hT2 : T₀₂ ≤ T := le_trans (le_max_right T₀₁ T₀₂) hT
  have hb1 := h1 S P N B hM hvel T hT1 s hs
  have hb2 := h2 S P N B hM hvel T hT2 s hs
  dsimp only at hb1 hb2
  constructor
  · intro m z hz
    have hznn : (0 : ℝ) ≤ z := le_trans zero_le_one hz
    have hm := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hznn
    have hexp : Real.exp (-(c₁ * z)) ≤ Real.exp (-(min c₁ c₂ * z)) := by
      rw [Real.exp_le_exp]
      linarith only [hm]
    exact le_trans (hb1 m z hz)
      (mul_le_mul (le_max_left C₁ C₂) hexp (Real.exp_pos _).le hCmax)
  · intro z hz
    have hznn : (0 : ℝ) ≤ z := le_trans zero_le_one hz
    have hm := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hznn
    have hexp : Real.exp (-(c₂ * z)) ≤ Real.exp (-(min c₁ c₂ * z)) := by
      rw [Real.exp_le_exp]
      linarith only [hm]
    exact le_trans (hb2 z hz)
      (mul_le_mul (le_max_right C₁ C₂) hexp (Real.exp_pos _).le hCmax)

end TetrominoDeposition.Speed
