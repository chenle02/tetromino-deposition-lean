/-
Le Chen. Interpolation between consecutive powers of two. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DyadicCube

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Endgame.Dyadic

/-- The real window estimate only needs to be used at the left endpoint. -/
lemma real_cube (B : ℝ → ℝ) {a A c C : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C)
    (hp : ∀ᶠ t : ℝ in atTop, 0 < B t)
    (hd : ∀ᶠ j : ℕ in atTop, a * (2:ℝ)^j ≤ B ((2:ℝ)^j) ^ 3 ∧
      B ((2:ℝ)^j) ^ 3 ≤ A * (2:ℝ)^j)
    (hw : ∀ᶠ s : ℝ in atTop,
      ∀ t : ℝ, s ≤ t → t ≤ 2 * s → c * B s ≤ B t ∧ B t ≤ C * B s) :
    ∀ᶠ t : ℝ in atTop, c^3 * a / 2 * t ≤ B t ^ 3 ∧ B t ^ 3 ≤ C^3 * A * t := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hd.and (ht.eventually (hp.and hw)))
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((2:ℝ)^j₀)]
    with t h1 h0
  obtain ⟨j, hleft, hright⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ) < 2)
  have hj : j₀ ≤ j :=
    Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      (h0.trans_lt hright))
  rw [pow_succ'] at hright
  obtain ⟨⟨hl, hu⟩, hb, hs⟩ := hj₀ j hj
  obtain ⟨htl, htu⟩ := hs t hleft hright.le
  constructor
  · calc
      _ = c^3 * (a * (t / 2)) := by ring
      _ ≤ c^3 * (a * 2^j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ha.le)
          (by positivity)
      _ ≤ c^3 * B ((2:ℝ)^j)^3 := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_pos hc hb).le htl 3
  · calc
      _ ≤ (C * B ((2:ℝ)^j))^3 := pow_le_pow_left₀ ((mul_pos hc hb).le.trans htl) htu 3
      _ = C^3 * B ((2:ℝ)^j)^3 := mul_pow _ _ _
      _ ≤ C^3 * (A * (2:ℝ)^j) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ _ := by rw [mul_assoc]; gcongr

lemma cube_two_thirds {b : ℝ} (hb : 0 < b) :
    (b^3) ^ (2/3 : ℝ) = b^2 := by
  rw [← Real.rpow_natCast_mul hb.le]
  norm_num

lemma real_square (B : ℝ → ℝ) {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hp : ∀ᶠ t : ℝ in atTop, 0 < B t)
    (hb : ∀ᶠ t : ℝ in atTop, a * t ≤ B t ^ 3 ∧ B t ^ 3 ≤ A * t) :
    ∀ᶠ t : ℝ in atTop, a ^ (2/3:ℝ) * t ^ (2/3:ℝ) ≤ B t ^ 2 ∧
      B t ^ 2 ≤ A ^ (2/3:ℝ) * t ^ (2/3:ℝ) := by
  filter_upwards [hp, hb, eventually_ge_atTop (0:ℝ)] with t h ht h0
  rw [← Real.mul_rpow ha.le h0, ← Real.mul_rpow hA.le h0, ← cube_two_thirds h]
  exact ⟨Real.rpow_le_rpow (by positivity) ht.1 (by norm_num),
    Real.rpow_le_rpow (by positivity) ht.2 (by norm_num)⟩

end TetrominoDeposition.Endgame.Dyadic
