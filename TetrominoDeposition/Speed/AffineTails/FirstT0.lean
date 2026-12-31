/-
Le Chen. Unit (iii) AffineTails: explicit `T₀` choice ensuring `1 ≤ T` and the
box-chain horizon inequality `s + κ * L ≤ 2 * T` from `D ≤ A * T^(5/8)` and
`L < M * D + 1` for `s ≤ T`, with `A, M, κ` independent of the model.
-/

module

public import TetrominoDeposition.Speed.AffineTails.DSize

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed
namespace AffineTails

def firstT0 (A M : ℝ) (κ : ℕ) : ℝ :=
  max (max ((4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) ^ (8 : ℕ)) (κ : ℝ)) 1

lemma firstT0_ge_one (A M : ℝ) (κ : ℕ) : 1 ≤ firstT0 A M κ := by
  exact le_max_right _ _

lemma firstT0_hor {A M : ℝ} {κ : ℕ} (hA : 1 ≤ A) (hM : 1 ≤ M) (hκ : (1 : ℝ) ≤ (κ : ℝ))
    {T D : ℝ} {L : ℕ} (hT : firstT0 A M κ ≤ T) (hD : D ≤ A * T ^ ((5 : ℝ) / 8))
    (hLub : (L : ℝ) < M * D + 1) :
    ∀ s : ℝ, s ≤ T → s + (κ : ℝ) * (L : ℝ) ≤ 2 * T := by
  intro s hsT
  have hκ0 : (0 : ℝ) ≤ (κ : ℝ) := by linarith
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hT₀1 : (1 : ℝ) ≤ firstT0 A M κ := firstT0_ge_one A M κ
  have hT1 : (1 : ℝ) ≤ T := le_trans hT₀1 hT
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT1
  have hT₀0 : (0 : ℝ) < firstT0 A M κ := lt_of_lt_of_le one_pos hT₀1
  have hB1 : (1 : ℝ) ≤ 4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1) := by
    have hkm : (1 : ℝ) ≤ (κ : ℝ) * M * A := by
      have h1 := mul_nonneg (sub_nonneg.mpr hκ) (sub_nonneg.mpr hM)
      have h2 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by linarith : (0 : ℝ) ≤ (κ : ℝ)) hM0)
      nlinarith
    nlinarith
  have hB8_le : (4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) ^ (8 : ℕ) ≤ firstT0 A M κ := by
    unfold firstT0 at hT ⊢
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_le : (κ : ℝ) ≤ firstT0 A M κ := by
    unfold firstT0
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hB8_le_T : (4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) ^ (8 : ℕ) ≤ T :=
    le_trans hB8_le hT
  have hpow_eq : ((4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) ^ (8 : ℕ) : ℝ) ^ ((3 : ℝ) / 8) =
      (4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) 8, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1))]
    rw [show ((8 : ℕ) : ℝ) * ((3 : ℝ) / 8) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrpow_le := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) ^ (8 : ℕ)) hB8_le_T (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 8)
  rw [hpow_eq] at hrpow_le
  have hBpos : (0 : ℝ) < 4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1) := by linarith
  have hB_cube : 4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1) ≤ (4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1)) ^ (3 : ℕ) := by
    have hm := mul_nonneg (mul_nonneg (sub_nonneg.mpr hB1) hBpos.le)
      (by linarith : (0 : ℝ) ≤ 4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1) + 1)
    nlinarith
  have hB_le_T38 : 4 * ((κ : ℝ) * M * A + (κ : ℝ) + 1) ≤ T ^ ((3 : ℝ) / 8) := by
    linarith
  have hTsplit : T ^ ((5 : ℝ) / 8) * T ^ ((3 : ℝ) / 8) = T := by
    rw [← Real.rpow_add hT0]
    norm_num
  have hT58nn : (0 : ℝ) ≤ T ^ ((5 : ℝ) / 8) := Real.rpow_nonneg hT0.le _
  have hT58ge1 : (1 : ℝ) ≤ T ^ ((5 : ℝ) / 8) := Real.one_le_rpow hT1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hB_le_T38 hT58nn
  rw [hTsplit] at hmul
  have hMD : M * D ≤ M * (A * T ^ ((5 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hD hM0
  have hL2 : (L : ℝ) ≤ M * (A * T ^ ((5 : ℝ) / 8)) + 1 := by linarith
  have hkL := mul_le_mul_of_nonneg_left hL2 hκ0
  have hκT58 : (κ : ℝ) ≤ (κ : ℝ) * T ^ ((5 : ℝ) / 8) := by
    have h1 := mul_le_mul_of_nonneg_left hT58ge1 hκ0
    linarith
  nlinarith

end AffineTails
end TetrominoDeposition.Speed
