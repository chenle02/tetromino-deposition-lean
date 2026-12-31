/-
Le Chen. Pure algebra for G02: integer telescoping of unit steps, the
square-difference subtraction identity and negative-power bounds.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixedTarget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Gaussian

namespace FlatProof

lemma sum_Ico_step (Y : ℕ → ℝ) {g k : ℕ} (hg : g ≤ k) :
    ∑ j ∈ Finset.Ico g k, (Y j - Y (j + 1)) = Y g - Y k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show g + (d + 1) = g + d + 1 by omega]
    rw [Finset.sum_Ico_succ_top (by omega : g ≤ g + d), ih (by omega)]
    ring

lemma price_sq_diff_ring (L S0 Sj Sj1 : ℝ) :
    (1 / 2 : ℝ) * ((L - Sj1) ^ 2 - (L - Sj) ^ 2 - ((S0 - Sj1) ^ 2 - (S0 - Sj) ^ 2)) =
      (L - S0) * (Sj - Sj1) := by ring

/-- From `m ≤ C * N^u` (`u > 0`), for `s > 0` one has `N^(-s) ≤ K * m^(-(s/u))`
with explicit `K = (C^(-(s/u)))⁻¹`. -/
lemma rpow_neg_of_mul_le {N m C u s : ℝ} (hN : 0 < N) (hm : 0 < m) (hC : 0 < C) (hu : 0 < u)
    (h : m ≤ C * N ^ u) (hs : 0 < s) :
    N ^ (-s) ≤ (C ^ (-(s / u)))⁻¹ * m ^ (-(s / u)) := by
  have hdiv : m / C ≤ N ^ u := by
    rw [div_le_iff₀ hC]
    linarith only [h] -- product order handled by linarith ring normalization
  have hmc : 0 < m / C := div_pos hm hC
  have hsu : 0 < s / u := div_pos hs hu
  have hrp := Real.rpow_le_rpow_of_nonpos hmc hdiv (neg_nonpos.mpr hsu.le)
  rw [← Real.rpow_mul hN.le, Real.div_rpow hm.le hC.le] at hrp
  have hexp : u * (-(s / u)) = -s := by field_simp
  rw [hexp] at hrp
  have heq : m ^ (-(s / u)) / C ^ (-(s / u)) =
      (C ^ (-(s / u)))⁻¹ * m ^ (-(s / u)) := by
    rw [div_eq_mul_inv]
    ring
  rwa [heq] at hrp

end FlatProof

end TetrominoDeposition.Gaussian
