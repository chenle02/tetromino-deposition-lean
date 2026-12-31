/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitLog

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {T D u C y h : ℝ} {k : ℕ}

/-- Error coefficient for a full slab, independent of the subdivision. -/
def exitError (S : Scales) (D C u : ℝ) (k : ℕ) :=
  C*(u + Real.log (2+S.t₀) + Real.log (2+D) + (k:ℝ)/S.a)^k*S.R

lemma exit_error_pos (hS : S.Physical v) (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) :
    0 < exitError S D C u k := by
  have := hS.a_pos
  have := zero_lt_one.trans_le hS.R_ge
  have := zero_lt_one.trans_le hC
  have := zero_lt_one.trans_le hu
  have := Real.log_nonneg (show 1 ≤ 2+D by linarith)
  have := Real.log_nonneg (show 1 ≤ 2+S.t₀ by linarith [hS.t₀_ge])
  unfold exitError
  positivity

lemma exit_allowance (hS : S.Physical v) (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hT : S.t₀ ≤ T) (hh : h ≤ T) {i j : ℤ}
    (hi : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ D*S.W T) :
    C*S.errB h*(allowance S T y u h i j)^k ≤ exitError S D C u k*S.B T := by
  have ht := zero_lt_one.trans_le (hS.t₀_ge.trans hT)
  have hw := power_width_pos hS ht
  have hh' := max_le hT hh
  have hp := hS.pos _ (zero_lt_one.trans_le (hS.t₀_ge.trans (le_max_left S.t₀ h)))
  have hr := zero_lt_one.trans_le hS.R_ge
  have hq := zero_lt_one.trans_le hC
  have hu' := zero_lt_one.trans_le hu
  have h₁ := Real.log_nonneg (show 1 ≤ 2+D by linarith)
  have h₂ := Real.log_nonneg (show 1 ≤ 2+S.t₀ by linarith [hS.t₀_ge])
  let L := u + Real.log (2+S.t₀) + Real.log (2+D)
  have hL : 0 ≤ L := by unfold L; positivity
  have hb := (hS.ratios _ _ (le_max_left S.t₀ h) hh').1
  have hratio := (div_le_iff₀ hr).mp hb
  have hs : 1 ≤ T/max S.t₀ h := (one_le_div
    (lt_max_of_lt_left (zero_lt_one.trans_le hS.t₀_ge))).mpr hh'
  have hU : 0 ≤ allowance S T y u h i j ∧
      allowance S T y u h i j ≤ L+Real.log (T/max S.t₀ h) := by
    unfold allowance L Scales.errW
    rw [max_eq_right hT]
    have hp₁ : 0 < max 1 h := lt_max_of_lt_left zero_lt_one
    have hp₂ := div_nonneg (le_min (abs_nonneg ((i:ℝ)-y)) (abs_nonneg ((j:ℝ)-y))) hw.le
    constructor
    · exact add_nonneg (add_nonneg hu'.le (Real.log_nonneg (by linarith [div_pos ht hp₁])))
        (Real.log_nonneg (by linarith))
    have hb' := Real.log_le_log (show 0 < 2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T by linarith)
      (add_le_add_right ((div_le_iff₀ hw).mpr hi) 2)
    linarith only [hb',exit_log hS.t₀_ge hT hh]
  have hpow := exit_log_pow hS.a_pos hk hL hs hU.1 hU.2
  have ha := hS.a_pos
  have h₃ : 0 ≤ (L+(k:ℝ)/S.a)^k := by positivity
  change C*S.B (max S.t₀ h)*_ ≤ C*(L+(k:ℝ)/S.a)^k*S.R*S.B T
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hpow.trans (mul_le_mul_of_nonneg_left hratio h₃)) (mul_pos hq hp).le
    _ = _ := by field_simp

end TetrominoDeposition.Shells.Interior
