/-
Le Chen. Conversion of the spatial error to a power of the age. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleGaussianWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Conversion

open Gaussian

variable {b : ℕ → ℝ} {p c d a C : ℝ} {n : ℕ}

/-- Dropping the extra factor n^d from the lower bound is enough here. -/
lemma decay (hn : 1 ≤ (n : ℝ)) (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hb : c * (n : ℝ) ^ p ≤ b n) :
    (Doubling.radius b d n : ℝ) ^ (-a) ≤
      (c ^ 2) ^ (-a) * (n : ℝ) ^ (-(2 * p * a)) := by
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have h : (c * (n : ℝ) ^ p) ^ 2 ≤ (Doubling.radius b d n : ℝ) := calc
    _ ≤ b n ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    _ ≤ (n : ℝ) ^ d * b n ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hn hd.le)
    _ ≤ _ := Nat.le_ceil _
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr ha.le)).trans_eq ?_
  rw [mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
    ← Real.rpow_mul_natCast hn'.le, ← Real.rpow_mul hn'.le]
  rw [Nat.cast_ofNat, show p * 2 * -a = -(2 * p * a) by ring]

lemma rate (hn : 1 ≤ (n : ℝ)) (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hC : 0 < C) (hb : 1 ≤ b n) (h : c * (n : ℝ) ^ p ≤ b n) :
    C * Real.sqrt (Doubling.radius b d n) * (Doubling.radius b d n : ℝ) ^ (-a) ≤
      2 * C * (c ^ 2) ^ (-a) * b n * (n : ℝ) ^ (-(2 * p * a - d / 2)) := by
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have h₁ := sqrt_radius hn hb hd
  have h₂ := decay hn hc hd ha h
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC.le) h₂
    (by positivity) (by positivity)).trans_eq ?_
  rw [show -(2 * p * a - d / 2) = d / 2 + -(2 * p * a) by ring, Real.rpow_add hn']
  ring

end TetrominoDeposition.Endgame.Triple.Conversion
