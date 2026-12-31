/-
Le Chen. T:sh-order, I15b. The two deterministic costs on the I15 schedule. Book, Chapter
20. Adapted from Sh/AnchorMixedTransfer/Rates.lean (SQ2 M2).
-/
module

public import TetrominoDeposition.Sh.UprightMixedTarget
public import TetrominoDeposition.Gaussian.FlatMixed.Scales

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh.UprightTransfer

open Graphical Gaussian.FlatProof

variable {C m n δ : ℝ}

/-- The clock comparison m ≤ C n pays for both negative powers of n. -/
lemma size_power (hC : 0 < C) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≤ C*n) (hd : 0 < δ) : m^δ ≤ C^δ * n^δ := by
  rw [← Real.mul_rpow hC.le (zero_le_one.trans hn)]
  exact Real.rpow_le_rpow (zero_le_one.trans hm) hmn hd.le

/-- Keep the extra site in the gap even when the unrounded gap is below one. -/
lemma gap_rate {a x : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≤ C*n) (hd : 0 < δ) (dx : δ ≤ x) (da : δ ≤ a/2) (dh : δ ≤ 1/2) :
    n^(-x) + Real.sqrt ((⌈m * n^(-a)⌉₊ : ℝ) / m) ≤ (2*C^δ+1)/m^δ := by
  have hm0 := zero_lt_one.trans_le hm
  have hn0 := zero_lt_one.trans_le hn
  have e : n^(-δ) ≤ C^δ / m^δ := by
    rw [le_div_iff₀ (by positivity), Real.rpow_neg hn0.le, inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    exact size_power hC hm hn hmn hd
  have ex := (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg dx)).trans e
  have ea : n^(-a) ≤ (C^δ/m^δ)^2 := by
    refine (Real.rpow_le_rpow_of_exponent_le hn (show -a ≤ 2*(-δ) by linarith only [da])).trans ?_
    rw [← rpow_sq hn0]
    exact pow_le_pow_left₀ (by positivity) e 2
  have em : 1/m ≤ (1/m^δ)^2 := by
    rw [div_pow, one_pow, rpow_sq hm0]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hm (show 2*δ ≤ 1 by linarith only [dh])
  have es : Real.sqrt ((⌈m*n^(-a)⌉₊ : ℝ) / m) ≤ C^δ/m^δ + 1/m^δ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity :
      0 ≤ m*n^(-a))).le hm0.le).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ hm0.ne']
    refine (add_le_add ea em).trans ?_
    rw [add_sq]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  exact (add_le_add ex es).trans_eq (by ring)

/-- At the real horizon T = n^(1+ζ) the ratio supplies two powers
of m^δ for the cutoff argument. The stated δ allows three. -/
lemma horizon_scale {b : ℝ → ℝ} {R t₀ p ζ : ℝ} {k : ℕ}
    (hb : ∀ t : ℝ, 0 < t → 0 < b t) (hR : 1 ≤ R)
    (low : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → (t/s)^p/R ≤ b t / b s)
    (hζ : 0 < ζ) (hC : 0 < C) (hd : 0 < δ) (dp : δ ≤ p*ζ/3)
    (hm : 1 ≤ m) (hk : 1 ≤ (k : ℝ)) (ht : t₀ ≤ (k : ℝ))
    (hmk : m ≤ C * k) (hbk : m ≤ b k ^ 2) :
    (k : ℝ) ≤ (horizonOf ζ k : ℝ) ∧
      1/(R*(C^δ)^2) * Real.sqrt m * (m^δ)^2 ≤ b (horizonOf ζ k) := by
  have hk0 := zero_lt_one.trans_le hk
  have hr := zero_lt_one.trans_le hR
  have hc : 0 < C^δ := by positivity
  have hkT : (k : ℝ) ≤ (horizonOf ζ k : ℝ) := by
    rw [horizonOf_coe]
    simpa using Real.rpow_le_rpow_of_exponent_le hk (show (1 : ℝ) ≤ 1+ζ by linarith)
  refine ⟨hkT, ?_⟩
  have hp := hb k hk0
  have hs := Real.sqrt_le_iff.mpr ⟨hp.le, hbk⟩
  have e : (horizonOf ζ k : ℝ) / k = (k : ℝ)^ζ := by
    rw [horizonOf_coe, Real.rpow_add hk0, Real.rpow_one, mul_div_cancel_left₀ _ hk0.ne']
  have h := low _ _ ht hkT
  rw [e, ← Real.rpow_mul hk0.le, le_div_iff₀ hp] at h
  have h2 : (m^δ)^2 ≤ (C^δ)^2 * (k : ℝ)^(ζ*p) := by
    refine (pow_le_pow_left₀ (by positivity) (size_power hC hm hk hmk hd) 2).trans ?_
    rw [mul_pow, rpow_sq hk0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk
      (by nlinarith only [hd, dp])) (by positivity)
  calc
    _ ≤ 1/(R*(C^δ)^2) * Real.sqrt m * ((C^δ)^2 * (k : ℝ)^(ζ*p)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (k : ℝ)^(ζ*p) / R * Real.sqrt m := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity)).trans h

end TetrominoDeposition.Sh.UprightTransfer
