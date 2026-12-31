/-
Le Chen. B09 pure absorption and fraction comparison lemmas for turning the summed dyadic
piece error into the range and motion bounds of E:tt-modulus with constants uniform in the
horizon D.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusChainSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

namespace PhysicalModulus

lemma log_linear_bound {u eps : ℝ} (hu : 0 < u) (heps : 0 < eps) :
    Real.log u ≤ eps * u + (-1 - Real.log eps) := by
  have hmul : Real.log (eps * u) = Real.log eps + Real.log u :=
    Real.log_mul (ne_of_gt heps) (ne_of_gt hu)
  have hle := Real.log_le_sub_one_of_pos (mul_pos heps hu)
  rw [hmul] at hle
  linarith

def absC (Kx : ℝ) : ℝ := (3 / 4) / (Kx + 1)

lemma absC_pos {Kx : ℝ} (hKx : 0 < Kx) : 0 < absC Kx := by
  unfold absC
  exact div_pos (by norm_num : (0 : ℝ) < 3 / 4) (by linarith)

def absKZ (K Kd : ℝ) : ℝ := 2 * K + |K * Kd| + 1

lemma absKZ_pos {K Kd : ℝ} (hK : 0 < K) : 0 < absKZ K Kd := by
  unfold absKZ
  have habs := abs_nonneg (K * Kd)
  linarith

lemma absorb_bound {U S x X Llog A K cS Kx eps Kd : ℝ}
    (hA1 : 1 ≤ A) (hS0 : 0 ≤ S) (hE : U + S ≤ K * (A + Llog + 1)) (hK : 0 < K)
    (hxcS : x ≤ cS * S) (hXKx : X ≤ Kx * S) (hKx : 0 < Kx)
    (hlog : Llog ≤ eps * x + Kd) (heps : 0 < eps)
    (hθ : K * eps * cS ≤ 1 / 4) :
    U + absC Kx * X ≤ absKZ K Kd * A := by
  have hKeps : 0 ≤ K * eps := mul_nonneg hK.le heps.le
  have h1 : K * Llog ≤ K * (eps * x + Kd) := mul_le_mul_of_nonneg_left hlog hK.le
  have h2a := mul_le_mul_of_nonneg_left hxcS hKeps
  have h2 : K * (eps * x) ≤ (K * eps * cS) * S := by linarith
  have h3 : (K * eps * cS) * S ≤ (1 / 4) * S :=
    mul_le_mul_of_nonneg_right hθ hS0
  have hKA : K ≤ K * A := by
    have h := mul_le_mul_of_nonneg_left hA1 hK.le
    simpa only [mul_one] using h
  have hAKd : K * Kd ≤ |K * Kd| * A := by
    have h1 := le_abs_self (K * Kd)
    have h2 := mul_le_mul_of_nonneg_left hA1 (abs_nonneg (K * Kd))
    rw [mul_one] at h2
    linarith
  have hUB : U + (3 / 4) * S ≤ absKZ K Kd * A := by
    unfold absKZ
    linarith
  have hAbsC : 0 < absC Kx := absC_pos hKx
  have hcKx : absC Kx * Kx ≤ 3 / 4 := by
    unfold absC
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < Kx + 1)).mpr
    linarith
  have hcX : absC Kx * X ≤ (3 / 4) * S := by
    have h1 := mul_le_mul_of_nonneg_left hXKx hAbsC.le
    have h2 := mul_le_mul_of_nonneg_right hcKx hS0
    have heq : absC Kx * (Kx * S) = (absC Kx * Kx) * S := by ring
    rw [heq] at h1
    linarith
  linarith

lemma lin_frac_div_le {C1 K2 BD Bt : ℝ} (hBD : 0 < BD) (hBt : 0 < Bt)
    (hBtBD : Bt ≤ BD) (hK2 : 0 ≤ K2) :
    (C1 * BD + K2) / BD ≤ C1 + K2 / Bt := by
  have heq : (C1 * BD + K2) / BD = C1 + K2 / BD := by
    rw [add_div, mul_div_cancel_right₀ C1 (ne_of_gt hBD)]
  rw [heq]
  have hdiv : K2 / BD ≤ K2 / Bt := div_le_div_of_nonneg_left hK2 hBt hBtBD
  linarith

lemma motion_ratio_le {disp BD BL Ra Kb CLa : ℝ}
    (hdisp : 0 ≤ disp) (hBD : 0 < BD) (hBL : 0 < BL) (hRa : 0 < Ra)
    (hBLb : BL ≤ Kb * CLa * Ra * BD) :
    disp / (BD ^ 2 * Ra) ≤ (2 * Kb * CLa) * ((disp / (2 * BL)) / BD) := by
  rw [div_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hBD 2) hRa)
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hBL) hBD)).mpr
  have hmul := mul_le_mul_of_nonneg_left hBLb
    (show (0 : ℝ) ≤ 2 * disp * BD from
      mul_nonneg (mul_nonneg (by norm_num) hdisp) hBD.le)
  linarith

end PhysicalModulus

end TetrominoDeposition.Cell
