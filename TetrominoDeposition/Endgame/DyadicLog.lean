/-
Le Chen. Summable errors in successive ratios. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DyadicTarget
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Endgame.Dyadic

lemma log_error {x a : ℝ} (h : |x - 1| ≤ a) (ha : a ≤ 1 / 2) :
    |Real.log x| ≤ 2 * a := by
  have h0 := (abs_nonneg _).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hx : 0 < x := by linarith
  have hi : x⁻¹ ≤ 1 + 2 * a := by
    rw [← one_div, div_le_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - a ≤ x by linarith)
      (show 0 ≤ 1 + 2 * a by positivity)]
  exact abs_le.mpr ⟨by linarith [Real.one_sub_inv_le_log_of_pos hx],
    by linarith [Real.log_le_sub_one_of_pos hx]⟩

/-- Only the tail needs to be positive. The initial log terms telescope. -/
lemma ratio_limit (u : ℕ → ℝ) {K r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hp : ∀ᶠ n in atTop, 0 < u n)
    (hs : ∀ᶠ n in atTop, |u (n+1) / u n - 1| ≤ K * r ^ n) :
    ∃ l : ℝ, 0 < l ∧ Tendsto u atTop (𝓝 l) := by
  have hz : Tendsto (fun n : ℕ => K * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul K
  let f := fun n => Real.log (u n)
  have hsum : Summable (fun n => f (n+1) - f n) := by
    apply Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one hr hr').mul_left (2 * K))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hp, (tendsto_add_atTop_nat 1).eventually hp, hs,
      hz.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn hn' hd ha
    change 0 < u (n+1) at hn'
    dsimp only [f]
    rw [Real.norm_eq_abs, ← Real.log_div hn'.ne' hn.ne', mul_assoc]
    exact log_error hd ha.le
  obtain ⟨s, h⟩ := hsum
  have ht : Tendsto f atTop (𝓝 (s + f 0)) := by
    simpa only [Finset.sum_range_sub f, sub_add_cancel] using h.tendsto_sum_nat.add_const (f 0)
  refine ⟨Real.exp (s + f 0), Real.exp_pos _, ?_⟩
  apply ((Real.continuous_exp.tendsto _).comp ht).congr'
  filter_upwards [hp] with n hn using Real.exp_log hn

end TetrominoDeposition.Endgame.Dyadic
