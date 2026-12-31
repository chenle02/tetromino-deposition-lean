/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitTime
public import TetrominoDeposition.Cell.TimeRatios
public import TetrominoDeposition.Cell.IntegerSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace JoinDeficit

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {g : ℝ → ℝ} {h : TailParameters} {T d s L : Time}
  {a u ν e θ C J A B D S X η q : ℝ}

lemma slope_bound (hc : MarkedClocks α ρ frames flags) (hu : |u| < a)
    (hx : 200*(96*Real.exp 1*(1+a)) ≤ X) :
    200*velocity ρ frames (marks ∘ flags) u ≤ X := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (speed_bounds (cell_inputs hc) .output u).2 (by norm_num)) (le_trans ?_ hx)
  gcongr

lemma short (hh : h.Valid) (hd : h.δ ≤ 1/10000) (hv : ConvexOn ℝ univ g)
    (he : ∀ y, g (-y) = g y) (hu : |u| < a) (hs : 1 ≤ (s:ℝ))
    (ht : 1 ≤ (T:ℝ)) (hη : 0 < η) (h₁ : η ≤ 1/2)
    (hx : (s:ℝ) = η*T) (hc : 1 ≤ C) (hk : C*η^((1:ℝ)/4) ≤ 1/200) :
    C*heightScale h g a u s 1 ≤ heightScale h g a u T 1 / 200 := by
  have hp := zero_lt_one.trans_le ht
  have hst : (s:ℝ) ≤ T := hx.trans_le
    (mul_le_of_le_one_left hp.le (by linarith))
  have hy := (envelope_ratios hh hv he hu hs le_rfl hst).2.1
  rw [hx,mul_div_cancel_right₀ _ hp.ne'] at hy
  have hR := hy.trans (Real.rpow_le_rpow_of_exponent_ge hη (by linarith)
    (show (1:ℝ)/4 ≤ 1/2-h.δ by linarith))
  have hS := zero_lt_one.trans_le (scale_solution hh hv he hu ht le_rfl).1
  have hz := mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mp hR) (zero_le_one.trans hc)
  rw [← hx] at hz
  linarith only [hz,mul_le_mul_of_nonneg_right hk hS.le]

end JoinDeficit

end TetrominoDeposition.Cell
