/-
Le Chen. The sum of the term bounds: the first term and the dyadic differences. Book, Chapter
17.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.EarlyUpper

/-- The fourth-norm bound h of the k-th term: (K4 + K5) b for the first term,
2 K5 b j⁻² with j = 2^(k-1) for the difference of H_{2j} and H_j. -/
def hOf (K4 K5 b : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (K4 + K5) * b else 2 * K5 * b * ((((2^(k-1) : ℕ) : ℝ))^2)⁻¹

/-- The window radius of the k-th term: 2^k W with W = b². -/
def rOf (b : ℝ) (k : ℕ) : ℝ := ((2^k : ℕ) : ℝ) * b^2

lemma rOf_one_le {b : ℝ} (hb : 1 ≤ b) (k : ℕ) : 1 ≤ rOf b k := by
  have h2 : (1:ℝ) ≤ ((2^k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have : 1 ≤ b^2 := by nlinarith
  unfold rOf; nlinarith

lemma hOf_nonneg {K4 K5 b : ℝ} (h4 : 0 ≤ K4) (h5 : 0 ≤ K5) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ hOf K4 K5 b k := by
  unfold hOf; split_ifs <;> positivity

/-- The first term is 12 (K4 + K5) b² / √L, the k-th difference at most
48 K5 b² 2^(-k) / √L, and the geometric sum is at most 2. -/
lemma sum_le {K4 K5 b ℓ : ℝ} (h5 : 0 ≤ K5) (hb : 1 ≤ b) (hℓ : 0 < ℓ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 12 * hOf K4 K5 b k * Real.sqrt (rOf b k) / Real.sqrt ℓ ≤
      (12 * (K4 + K5) + 96 * K5) * b^2 / Real.sqrt ℓ := by
  have hb0 : 0 ≤ b := by linarith
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  rw [Finset.sum_range_succ']
  have first : 12 * hOf K4 K5 b 0 * Real.sqrt (rOf b 0) / Real.sqrt ℓ =
      12 * (K4 + K5) * b^2 / Real.sqrt ℓ := by
    simp only [hOf, rOf, ↓reduceIte, pow_zero, Nat.cast_one, one_mul, Real.sqrt_sq hb0]
    ring
  have step : ∀ k : ℕ, 12 * hOf K4 K5 b (k + 1) * Real.sqrt (rOf b (k + 1)) / Real.sqrt ℓ ≤
      48 * K5 * b^2 / Real.sqrt ℓ * (1/2)^k := by
    intro k
    have hx : (1:ℝ) ≤ ((2^(k+1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hsq : Real.sqrt (rOf b (k + 1)) ≤ ((2^(k+1) : ℕ) : ℝ) * b := by
      unfold rOf
      calc Real.sqrt (((2^(k+1) : ℕ) : ℝ) * b^2)
          ≤ Real.sqrt ((((2^(k+1) : ℕ) : ℝ) * b)^2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = ((2^(k+1) : ℕ) : ℝ) * b := Real.sqrt_sq (by positivity)
    have hh : hOf K4 K5 b (k + 1) = 2 * K5 * b * ((((2^k : ℕ) : ℝ))^2)⁻¹ := by
      simp only [hOf, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hh, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]
    have hp : (0:ℝ) < ((2^k : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos k
    have e1 : ((2^(k+1) : ℕ) : ℝ) = 2 * ((2^k : ℕ) : ℝ) := by push_cast; ring
    calc 12 * (2 * K5 * b * ((((2^k : ℕ) : ℝ))^2)⁻¹) * Real.sqrt (rOf b (k + 1))
        ≤ 12 * (2 * K5 * b * ((((2^k : ℕ) : ℝ))^2)⁻¹) * (((2^(k+1) : ℕ) : ℝ) * b) := by
          gcongr
      _ = 48 * K5 * b^2 * ((((2^k : ℕ) : ℝ))⁻¹) := by
          rw [e1]; field_simp; ring
      _ = 48 * K5 * b^2 * (1/2)^k := by
          push_cast; rw [one_div, inv_pow]
  have geo := sum_geometric_two_le n
  calc ∑ k ∈ Finset.range n, 12 * hOf K4 K5 b (k + 1) * Real.sqrt (rOf b (k + 1)) / Real.sqrt ℓ
        + 12 * hOf K4 K5 b 0 * Real.sqrt (rOf b 0) / Real.sqrt ℓ
      ≤ ∑ k ∈ Finset.range n, 48 * K5 * b^2 / Real.sqrt ℓ * (1/2)^k
        + 12 * (K4 + K5) * b^2 / Real.sqrt ℓ := by
        rw [first]; gcongr with k; exact step k
    _ = 48 * K5 * b^2 / Real.sqrt ℓ * ∑ k ∈ Finset.range n, (1/2:ℝ)^k
        + 12 * (K4 + K5) * b^2 / Real.sqrt ℓ := by rw [Finset.mul_sum]
    _ ≤ 48 * K5 * b^2 / Real.sqrt ℓ * 2 + 12 * (K4 + K5) * b^2 / Real.sqrt ℓ := by
        gcongr
    _ = (12 * (K4 + K5) + 96 * K5) * b^2 / Real.sqrt ℓ := by ring

end TetrominoDeposition.Ring.EarlyUpper
