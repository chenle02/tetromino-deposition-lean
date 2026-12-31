/-
Le Chen. The number of sites and the decay exponent for their total loss. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {b : ℕ → ℝ} {n : ℕ} {d e C : ℝ}

lemma count (hn : 1 ≤ (n : ℝ)) (hd : 0 < d) (hb : 1 ≤ b n) (hu : b n ≤ (n : ℝ)) :
    ((Gaussian.radius (Offers.window b d n)).card : ℝ) ≤ 3 * (n : ℝ) ^ (d + 2) := by
  have hcard (m : ℕ) : (Gaussian.radius m).card = 2 * m + 1 := by
    rw [Gaussian.radius, Int.card_Icc]
    omega
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have h : (Offers.window b d n : ℝ) ≤ (n : ℝ) ^ (d + 2) := by
    rw [Real.rpow_add hn', Real.rpow_two]
    exact (Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ d * b n ^ 2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hb) hu 2) (by positivity))
  have h₁ := Real.one_le_rpow hn (show 0 ≤ d + 2 by positivity)
  rw [hcard]
  push_cast
  linarith only [h, h₁]

lemma rate (hn : 1 ≤ (n : ℝ)) (hd : 0 < d) (hb : 1 ≤ b n) (hu : b n ≤ (n : ℝ))
    (hC : 0 < C) :
    2 * (((Gaussian.radius (Offers.window b d n)).card : ℝ) *
      (C * (n : ℝ) ^ (-(e + d + 2)))) ≤ 6 * C * b n * (n : ℝ) ^ (-e) := by
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  calc
    _ ≤ 2 * (3 * (n : ℝ) ^ (d + 2) * (C * (n : ℝ) ^ (-(e + d + 2)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (count hn hd hb hu) (by positivity)) (by norm_num)
    _ = 6 * C * (n : ℝ) ^ (-e) := by
      rw [show -e = (d + 2) + -(e + d + 2) by ring,
        Real.rpow_add hn' (d + 2) (-(e + d + 2))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hb)
      (by positivity)

end TetrominoDeposition.Endgame.Triple.FirstInterval
