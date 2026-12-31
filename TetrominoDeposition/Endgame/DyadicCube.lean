/-
Le Chen. The cube of the scale at dyadic times. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DyadicLog

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Endgame.Dyadic

lemma relative_error {x y b c A w : ℝ} (hx : 0 < x) (hc : 0 < c)
    (ha : 0 ≤ A) (hw : 0 ≤ w) (hl : c * b ≤ x) (he : |y - 2*x| ≤ A * w * b) :
    |y / (2*x) - 1| ≤ A / (2*c) * w := by
  have hp : 0 < 2*x := by positivity
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have hb : b ≤ x / c := (le_div_iff₀ hc).mpr ((mul_comm b c).le.trans hl)
  calc
    _ ≤ A * w * (x / c) := he.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg ha hw))
    _ = _ := by ring

/-- The geometric factor on the j-th dyadic interval is (2^(-δ))^j. -/
lemma curvature_limit (R : ℕ → ℝ) (B : ℝ → ℝ) {c δ A : ℝ}
    (hc : 0 < c) (hd : 0 < δ) (ha : 0 < A)
    (hp : ∀ᶠ t : ℝ in atTop, 0 < B t)
    (hl : ∀ᶠ n : ℕ in atTop, c * B (n : ℝ) ^ 3 ≤ R n)
    (he : ∀ᶠ n : ℕ in atTop,
      |R (2*n) - 2 * R n| ≤ A * (n : ℝ) ^ (-δ) * B (n : ℝ) ^ 3) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun j : ℕ => R (2^j) / (2:ℝ)^j) atTop (𝓝 l) := by
  have hR : ∀ᶠ n in atTop, 0 < R n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hp, hl] with n hn hn'
    exact lt_of_lt_of_le (by positivity) hn'
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have hr := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hd)
  apply ratio_limit _ (K := A / (2*c)) (by positivity) hr
  · filter_upwards [ht.eventually hR] with j hj using div_pos hj (by positivity)
  filter_upwards [ht.eventually hR, ht.eventually hl, ht.eventually he] with j hj hj' hj''
  have hb : R (2^(j+1)) / (2:ℝ)^(j+1) / (R (2^j) / (2:ℝ)^j) =
      R (2 * 2^j) / (2 * R (2^j)) := by
    rw [pow_succ' (2:ℕ), pow_succ' (2:ℝ)]
    field_simp
  have hw : (((2^j : ℕ) : ℝ) ^ (-δ)) = ((2:ℝ) ^ (-δ)) ^ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [hb, ← hw]
  exact relative_error hj hc ha.le (by positivity) hj' hj''

lemma dyadic_cube (R : ℕ → ℝ) (B : ℝ → ℝ) {c C l : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hl : 0 < l)
    (hcube : ∀ᶠ n : ℕ in atTop, c * B (n : ℝ) ^ 3 ≤ R n ∧ R n ≤ C * B (n : ℝ) ^ 3)
    (hlim : Tendsto (fun j : ℕ => R (2^j) / (2:ℝ)^j) atTop (𝓝 l)) :
    ∀ᶠ j : ℕ in atTop, (l / 2 / C) * (2:ℝ)^j ≤ B ((2:ℝ)^j) ^ 3 ∧
      B ((2:ℝ)^j) ^ 3 ≤ (2*l / c) * (2:ℝ)^j := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [ht.eventually hcube, hlim.eventually_const_lt (half_lt_self hl),
    hlim.eventually_lt_const (show l < 2*l by linarith)] with j hj h1 h2
  rw [Nat.cast_pow, Nat.cast_ofNat] at hj
  have hp : 0 < (2:ℝ)^j := by positivity
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C]
    exact ((lt_div_iff₀ hp).mp h1).le.trans hj.2
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
    exact hj.1.trans ((div_lt_iff₀ hp).mp h2).le

end TetrominoDeposition.Endgame.Dyadic
