/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LargeLogTime
public import TetrominoDeposition.Cell.SpreadReflection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

universe v

theorem spatialLog : SpatialLog.{v} := by
  intro α ha
  obtain ⟨C,d,t₀,hC,hd,h0,hs⟩ := all_spreads.{v} α ha
  let c := min C 1
  have hc : 0 < c := lt_min hC zero_lt_one
  obtain ⟨b,hb⟩ := log_allowance (show 0 < c*d/96 by positivity)
  refine ⟨min (c*d/96) c,d,max t₀ b,by positivity,hd,h0.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N B h T ht u L J ℓ
  obtain ⟨ht₀,htb⟩ := max_le_iff.mp ht
  obtain ⟨hℓ,hl⟩ := hb T htb
  have hj (n : ℕ) (hn : 2 ≤ n) (hn' : (n:ℝ)*(1+L)^2 ≤ d*(T:ℝ)) :
      c*((n:ℝ)-1) ≤ J n*(1+J n)*ℓ^2 := by
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (by have : (2:ℝ) ≤ n := by exact_mod_cast hn
          linarith)) (hs Ω P N B h T ht₀ u n hn hn')
  have hL : 0 ≤ L := mad_nonneg _ _ _ _ _
  constructor
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) T.coe_nonneg).trans
      (remove_one hL (cutoff_fourth hL hℓ T.coe_nonneg hc (min_le_right _ _) hd ?_) hl)
    intro n hn hn'
    exact ⟨J n,spread_nonneg _ _ _ _ _ _,spread_upper h T u n,hj n hn hn'⟩
  intro n hn hn'
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (hj n hn hn')

end TetrominoDeposition.Cell
