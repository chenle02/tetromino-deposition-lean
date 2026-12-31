/-
Le Chen. The two dyadic sums in E:sh-variance-8. Book, Chapter 20. The series
estimate in Sh.Lower.cost_series uses Cell.IncrementSupply.series_bound.
-/
module

public import TetrominoDeposition.Sh.Lower.CostGeometric

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment.Gains

/-- Squaring the cutoff pays for the weight 2^m while leaving a
summable factor in both indices. In particular j may be below m. -/
private lemma two_levels {D S : ℝ} (hS : 0 ≤ S) {F : ℕ → ℝ≥0∞}
    (h : ∀ j, F j ≤ ENNReal.ofReal (S / 8^j)) :
    (∑' m : ℕ, (2:ℝ≥0∞)^m *
      ∑' j : ℕ, if 32 * (2:ℝ)^m ≤ D * 2^j then F j else 0) ≤
        ENNReal.ofReal (4 * S * D^2) := by
  refine le_trans (b := ∑' m : ℕ, ENNReal.ofReal (2 * (S * D^2) * (1/2)^m)) ?_ ?_
  · refine tsum_le_tsum fun m => ?_
    rw [mul_assoc (2:ℝ), ← Lower.sum_cost_halves (by positivity), ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j => ?_
    split_ifs with hcut
    · refine (mul_le_mul_right (h j) _).trans ?_
      have e₂ : (2:ℝ≥0∞)^m = ENNReal.ofReal (2^m) := by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp
      rw [e₂, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h₀ : (2:ℝ)^m ≤ D * 2^j := by
        linarith only [hcut,show (0:ℝ) ≤ 2^m by positivity]
      have h₁ : (1/4:ℝ)^j ≤ D^2 * (1/4)^m := by
        rw [one_div_pow,one_div_pow,← div_eq_mul_one_div,div_le_div_iff₀
          (by positivity) (by positivity),one_mul]
        have sq := pow_le_pow_left₀ (by positivity) h₀ 2
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm j 2,
          pow_mul, pow_mul, show (2:ℝ)^2 = 4 by norm_num] at sq
        exact sq
      have he : S / 8^j = S * (1/4)^j * (1/2)^j := by
        rw [mul_assoc, ← mul_pow, div_eq_mul_inv, ← inv_pow]; norm_num
      have hf : (2:ℝ)^m * (1/4)^m = (1/2)^m := by
        rw [← mul_pow]; norm_num
      rw [he]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ hS) (by positivity : (0:ℝ) ≤ (1/2)^j))
          (by positivity : (0:ℝ) ≤ 2^m)).trans_eq ?_
      rw [← hf]
      ring
    · rw [mul_zero]
      exact bot_le
  · rw [Lower.sum_cost_halves (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The constant precedes the scale, which may vanish. Use ω = λ/2. -/
lemma weighted_series {lam C J c D : ℝ}
    (hl : 0 < lam) (hl₁ : lam < 1) (hC : 0 < C)
    (hJ : 0 < J) (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 ≤ s → ∀ A : ℕ → ℝ≥0∞,
      (∀ j : ℕ, A j ≤ ENNReal.ofReal
        (C * s * Real.exp (C * (D * (2:ℝ)^j)^(1-lam)))) →
      (∑' m : ℕ, (2:ℝ≥0∞)^m * ∑' j : ℕ, if 32 * (2:ℝ)^m ≤ D * 2^j then
        ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-lam/2))) * A j else 0) ≤
          ENNReal.ofReal (K * s) := by
  obtain ⟨S,hS,hw⟩ := Lower.cost_series hJ hD hC hc
    (show lam/2 < 1 by linarith) (show lam/2 < lam by linarith)
  have hd : 0 < D := zero_lt_one.trans_le hD
  refine ⟨4*S*D^2, by positivity, fun s hs A hA => ?_⟩
  let F := fun h : ℝ => ENNReal.ofReal (C * Real.exp (C * h^(1-lam)))
  have hb := hw F (fun _ _ => le_rfl)
  let G := fun j : ℕ => ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-lam/2))) * A j
  have hg (j : ℕ) : G j ≤ ENNReal.ofReal (S * s / 8^j) := by
    have hh : A j ≤ F (D * 2^j) * ENNReal.ofReal s := by
      unfold F
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact (hA j).trans_eq (congrArg ENNReal.ofReal (by ring))
    unfold G
    refine (mul_le_mul_right hh _).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_left (hb j) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  exact (two_levels (D := D) (mul_nonneg hS.le hs) hg).trans_eq
    (congrArg ENNReal.ofReal (by ring))

end TetrominoDeposition.Sh.AnchorMoment.Gains
