/-
Le Chen. The closing estimate of the upper bound of E:power-cost: a gain of k^(−1+τ/2)/4 over
the time k⁴ with chance at least exp(−C k³), at every large k, gives the power bound of the
rate. Real analysis only. Book, Chapter 15. Statement `Rate.UpperOfBoost` in
Cell/PowerRateParts.lean.
-/
module

public import TetrominoDeposition.Cell.PowerRateParts
public import TetrominoDeposition.Cell.PowerRateScales

@[expose] public section
noncomputable section

open MeasureTheory Set

universe u

namespace TetrominoDeposition.Cell

namespace Rate

variable {α : unitInterval}

theorem upperOfBoost : UpperOfBoost.{u} α := by
  intro I hI τ C hτ hτ1 hC ⟨k₀,h⟩
  refine upper_of_scales (θ := 1 - τ/2) (a := 1/4) (C := C) hI.2.2.1 (by linarith) (by linarith)
    (by norm_num) hC (k₀ := k₀) fun k hk hk1 => ?_
  have hkr : (0:ℝ) < k := by exact_mod_cast hk1
  obtain ⟨Ω,_,P,_,N,B,hc,hp⟩ := h k hk
  have hb : 0 < (k:ℝ)^(-1 + τ/2) / 4 := div_pos (Real.rpow_pos_of_pos hkr _) (by norm_num)
  have e : 1/4 * (k:ℝ)^(-(1 - τ/2)) = (k:ℝ)^(-1 + τ/2) / 4 := by
    rw [show -(1 - τ/2) = -1 + τ/2 by ring]; ring
  obtain ⟨-,hglb,-⟩ := hI.1 Ω P N B hc _ hb
  have g : I ((k:ℝ)^(-1 + τ/2) / 4) ≤
      -(Real.log (gainProb P N B ((k:ℝ)^(-1 + τ/2) / 4) (k^4)) / ((k^4 : ℕ) : ℝ)) :=
    hglb.1 ⟨k^4,Nat.one_le_pow _ _ hk1,rfl⟩
  have hl : -(C * (k:ℝ)^3) ≤ Real.log (gainProb P N B ((k:ℝ)^(-1 + τ/2) / 4) (k^4)) := by
    have := Real.log_le_log (Real.exp_pos _) hp
    rwa [Real.log_exp] at this
  have hk4 : (0:ℝ) < (k:ℝ)^4 := by positivity
  rw [e]
  refine g.trans ?_
  rw [Nat.cast_pow, ← neg_div, div_le_div_iff₀ hk4 hkr]
  calc -Real.log (gainProb P N B ((k:ℝ)^(-1 + τ/2) / 4) (k^4)) * k
      ≤ C * (k:ℝ)^3 * k := mul_le_mul_of_nonneg_right (by linarith) hkr.le
    _ = C * (k:ℝ)^4 := by ring

end Rate

end TetrominoDeposition.Cell
