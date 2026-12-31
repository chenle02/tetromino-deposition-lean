/-
Le Chen. The last step of the upper bound of E:power-cost: a bound C/k of the rate at the
gains a k^(−θ), for all large integers k, gives the power bound with 1 + σ = 1/θ on (0,1],
since consecutive k have bounded ratios of gains and the rate is nondecreasing. Book, Chapter
15. Real analysis only.
-/
module

public import TetrominoDeposition.Cell.PowerRateTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.Rate

lemma upper_of_scales {I : ℝ → ℝ} (mono : MonotoneOn I (Ici 0)) {θ a C : ℝ}
    (hθ : 1 / 2 < θ) (hθ1 : θ < 1) (ha : 0 < a) (hC : 0 < C) {k₀ : ℕ}
    (h : ∀ k : ℕ, k₀ ≤ k → 1 ≤ k → I (a * (k : ℝ) ^ (-θ)) ≤ C / k) : RateUpper I := by
  have hθ0 : 0 < θ := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + (1 / θ - 1) := ⟨_, rfl⟩
  have hsθ : s = 1 / θ := by rw [hs]; ring
  have hs0 : 0 < s := by rw [hsθ]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max k₀ 1 := ⟨_, rfl⟩
  have hK0 : k₀ ≤ K := hK ▸ le_max_left _ _
  have hK1 : 1 ≤ K := hK ▸ le_max_right _ _
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = a / ((K : ℝ) + 1) ^ θ := ⟨_, rfl⟩
  have hM : 0 < ((K : ℝ) + 1) ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hb₀0 : 0 < b₀ := by rw [hb₀]; positivity
  have has : 0 < a ^ s := Real.rpow_pos_of_pos ha s
  have hbs : 0 < b₀ ^ s := Real.rpow_pos_of_pos hb₀0 s
  refine ⟨1 / θ - 1, 2 * C / a ^ s + |I 1| / b₀ ^ s + 1, ?_, ?_, by positivity, ?_⟩
  · rw [sub_pos, lt_div_iff₀ hθ0]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hθ0]
    linarith
  intro b hb hb1
  rw [← hs]
  have hbs' : 0 < b ^ s := Real.rpow_pos_of_pos hb s
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (a / b) ^ s := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.rpow_pos_of_pos (div_pos ha hb) s
  have hxθ : x ^ θ = a / b := by
    rw [hx, ← Real.rpow_mul (div_pos ha hb).le, hsθ, one_div, inv_mul_cancel₀ hθ0.ne',
      Real.rpow_one]
  have hxs : x = a ^ s / b ^ s := by rw [hx, Real.div_rpow ha.le hb.le]
  have e1 : 0 ≤ 2 * C / a ^ s * b ^ s := by positivity
  have e2 : 0 ≤ |I 1| / b₀ ^ s * b ^ s := by positivity
  rcases le_or_gt ((K : ℝ) + 1) x with hc | hc
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊x⌋₊ := ⟨_, rfl⟩
    have hKk : K ≤ k := hk ▸ Nat.le_floor (by linarith)
    have hk1 : 1 ≤ k := hK1.trans hKk
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
    have hkx : (k : ℝ) ≤ x := hk ▸ Nat.floor_le hx0.le
    have hxk : x < (k : ℝ) + 1 := hk ▸ Nat.lt_floor_add_one x
    have hkθ : (k : ℝ) ^ θ ≤ a / b := hxθ ▸ Real.rpow_le_rpow hkr.le hkx hθ0.le
    have hkθ0 : 0 < (k : ℝ) ^ θ := Real.rpow_pos_of_pos hkr θ
    have hle : b ≤ a * (k : ℝ) ^ (-θ) := by
      rw [Real.rpow_neg hkr.le, ← div_eq_mul_inv, le_div_iff₀ hkθ0]
      rw [le_div_iff₀ hb] at hkθ
      linarith
    have h1 := mono (mem_Ici.mpr hb.le) (mem_Ici.mpr (hb.le.trans hle)) hle
    have h2 := h k (hK0.trans hKk) hk1
    have h3 : C / k ≤ 2 * C / x := by
      rw [div_le_div_iff₀ hkr hx0]
      nlinarith
    have h4 : 2 * C / x = 2 * C / a ^ s * b ^ s := by
      rw [hxs]
      field_simp
    linarith
  · have h1 : a / b < ((K : ℝ) + 1) ^ θ := hxθ ▸ Real.rpow_lt_rpow hx0.le hc hθ0
    have h2 : b₀ ≤ b := by
      rw [hb₀, div_le_iff₀ hM]
      rw [div_lt_iff₀ hb] at h1
      linarith
    have h3 : b₀ ^ s ≤ b ^ s := Real.rpow_le_rpow hb₀0.le h2 hs0.le
    have h4 := mono (mem_Ici.mpr hb.le) (mem_Ici.mpr zero_le_one) hb1
    have h5 : |I 1| ≤ |I 1| / b₀ ^ s * b ^ s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hbs]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    linarith [le_abs_self (I 1)]

end TetrominoDeposition.Cell.Rate
