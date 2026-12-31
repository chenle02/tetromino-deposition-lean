/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.DyadicScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

open scoped Topology

lemma deficit_of_doubling {m : Time → ℝ} {C v : ℝ} (hc : 0 < C)
    (hb : ∀ t, m (t+t) - 2*m t ≤ C*biasScale t) (h₀ : 0 ≤ m 0)
    (hv : Tendsto (fun s : Time => m s / (s:ℝ)) atTop (𝓝 v)) (t : Time) :
    (t:ℝ)*v - m t ≤ 4*C*biasScale t := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
  · subst t
    simp only [NNReal.coe_zero,zero_mul,zero_sub]
    exact (neg_nonpos.mpr h₀).trans (mul_nonneg (by positivity) (biasScale_pos _).le)
  have ht' : 0 < (t:ℝ) := ht
  have hl := hv.comp ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:Time) < 2)).atTop_mul_const ht)
  have he : v ≤ (m t + 4*C*biasScale t)/(t:ℝ) := by
    apply le_of_tendsto hl
    filter_upwards with n
    simp only [comp_apply,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat]
    rw [div_le_div_iff₀ (by positivity) ht']
    have hi := allow_bias hc hb t n
    have hp := mul_nonneg (show 0 ≤ 4*C by positivity) (biasScale_pos (2^n*t)).le
    have hi' : m (2^n*t) ≤ 2^n*(m t+4*C*biasScale t) :=
      (le_add_of_nonneg_right hp).trans hi
    linarith only [mul_le_mul_of_nonneg_right hi' ht'.le]
  linarith only [(le_div_iff₀ ht').mp he]

end TetrominoDeposition.Cell
