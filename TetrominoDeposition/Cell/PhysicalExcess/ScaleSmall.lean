/-
Le Chen. The common slope at the short age. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleDropUpper

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.PhysicalExcess

lemma scale_square {a b s r n : ℝ} (hs : 0 < s) (hr : 0 < r) (hn : r = n * s)
    (h : a ^ 2 / s ≤ 2 * (b ^ 2 / r)) : n * a ^ 2 ≤ 2 * b ^ 2 := by
  rw [← mul_div_assoc, div_le_div_iff₀ hs hr, hn] at h
  apply le_of_mul_le_mul_right _ hs
  linarith only [h]

lemma slope_small {v B : ℝ → ℝ} {s r n c : ℝ} (hB : PhysicalScaleProps v B)
    (hs : 0 < s) (hn : 1 ≤ n) (hr : r = n*s) (hc : 0 < c) (hcn : 2 ≤ c^2*n)
    (hflat : B s ^ 2 / s ≤ 2 * (B r ^ 2 / r)) : (1 / B r)*B s ≤ c := by
  have hn0 := zero_lt_one.trans_le hn
  have hr0 : 0 < r := hr.symm ▸ mul_pos hn0 hs
  have hBr := hB.1 r hr0
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hBr]
  apply le_of_sq_le_sq _ (mul_nonneg hc.le hBr.le)
  apply le_of_mul_le_mul_left _ hn0
  refine (scale_square hs hr0 hr hflat).trans ?_
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hcn (sq_nonneg (B r))]

/-- The upper square-root ratio implies this weaker linear comparison. -/
lemma scale_linear {v B : ℝ → ℝ} {s r n : ℝ} (hB : PhysicalScaleProps v B)
    (hs : 0 < s) (hn : 1 ≤ n) (hr : r = n*s) : B r ≤ n * B s := by
  have hsr : s ≤ r := hr.symm ▸ le_mul_of_one_le_left hs.le hn
  have hu := hB.2.2.2.2.2 s r hs hsr
  have he : r / s = n := (div_eq_iff hs.ne').mpr hr
  rw [he] at hu
  have hsq : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr
    ⟨zero_le_one.trans hn, by nlinarith only [hn]⟩
  exact (div_le_iff₀ (hB.1 s hs)).mp (hu.trans hsq)

end TetrominoDeposition.Cell.PhysicalExcess
