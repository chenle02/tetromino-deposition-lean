/-
Le Chen. Pointwise h -> infinity limit and (1/2)x^2 domination of the truncated price integral
remainder, for use with dominated convergence.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.PriceIntegralElem

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

lemma price_pos_part_Icc_eq_rem (x h : ℝ) (hh : 0 ≤ h) :
    (∫ b in Set.Icc (-h) h, max (x - b) 0) - h ^ 2 / 2 - h * x =
      (1/2 : ℝ) * x ^ 2 - (1/2 : ℝ) * (max (|x| - h) 0) ^ 2 := by
  have h0 := price_pos_part_Icc x h hh
  linarith

lemma price_pos_part_sq_le (x h : ℝ) (hh : 0 ≤ h) :
    (max (|x| - h) 0) ^ 2 ≤ x ^ 2 := by
  have h0 : 0 ≤ max (|x| - h) 0 := le_max_right _ _
  have h1 : max (|x| - h) 0 ≤ |x| := max_le (by linarith [abs_nonneg x]) (abs_nonneg x)
  have hs := mul_self_le_mul_self h0 h1
  simpa [sq, sq_abs] using hs

lemma price_pos_part_rem_abs_le (x h : ℝ) (hh : 0 ≤ h) :
    |((∫ b in Set.Icc (-h) h, max (x - b) 0) - h ^ 2 / 2 - h * x) - (1/2 : ℝ) * x ^ 2| ≤
      (1/2 : ℝ) * x ^ 2 := by
  rw [price_pos_part_Icc_eq_rem x h hh]
  have h1 : (1/2 : ℝ) * x ^ 2 - (1/2 : ℝ) * (max (|x| - h) 0) ^ 2 - (1/2 : ℝ) * x ^ 2 =
      -((1/2 : ℝ) * (max (|x| - h) 0) ^ 2) := by ring
  rw [h1, abs_neg, abs_of_nonneg (by positivity)]
  have h2 := price_pos_part_sq_le x h hh
  nlinarith

lemma price_pos_part_tendsto (x : ℝ) :
    Filter.Tendsto (fun h : ℝ => (∫ b in Set.Icc (-h) h, max (x - b) 0) - h ^ 2 / 2 - h * x)
      Filter.atTop (nhds ((1/2 : ℝ) * x ^ 2)) := by
  have hev : ∀ᶠ h : ℝ in Filter.atTop,
      (∫ b in Set.Icc (-h) h, max (x - b) 0) - h ^ 2 / 2 - h * x = (1/2 : ℝ) * x ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop |x|, Filter.eventually_ge_atTop (0:ℝ)] with h hx hh
    rw [price_pos_part_Icc_eq_rem x h hh]
    have hm : max (|x| - h) 0 = 0 := max_eq_right (by linarith)
    rw [hm]
    ring
  exact Filter.Tendsto.congr' (hev.mono fun h hh => hh.symm) (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (1/2 : ℝ) * x ^ 2) Filter.atTop (nhds _))

end TetrominoDeposition.Exchange.PriceIdentity
