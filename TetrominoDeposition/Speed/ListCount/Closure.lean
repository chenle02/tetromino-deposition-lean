/-
Le Chen. ListCount: assembly of the variation bounds and the
finite encoding into the exponential bound on `S.ncard`.
-/
module

public import TetrominoDeposition.Speed.ListCount.Encoding

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Speed
namespace ListCount

/-- Constant in the exponent, depending on `ρ` only. -/
def expConst (ρ : ℝ) : ℝ :=
  (2 / ρ + 1) / Real.log 2 +
    (2 / ρ + 1) * (2 + Real.log (5 + 2 / ρ) / Real.log 2)

lemma expConst_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < expConst ρ := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : (0 : ℝ) < 2 / ρ + 1 := by positivity
  have h2ρ : (0 : ℝ) < 2 / ρ := by positivity
  have hlogα : (0 : ℝ) < Real.log (5 + 2 / ρ) :=
    Real.log_pos (by linarith)
  unfold expConst
  exact add_pos (div_pos hA1 hlog2)
    (mul_pos hA1 (by have := div_pos hlogα hlog2; linarith))

/-- Conversion of the natural-number encoding bound into the exponential bound. -/
lemma ncard_real_le_exp {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) {V : ℝ} (hV : 0 ≤ V)
    {B M : ℕ}
    (hB_ub : (B : ℝ) < 2 + V / ρ) (hM_ub : (M : ℝ) ≤ 2 * V / ρ + 1)
    (hcard : (centreSet ρ k V).ncard ≤
      (M + 1) * ((pairUniv k B).card + 1) ^ M) :
    ((centreSet ρ k V).ncard : ℝ) ≤
      Real.exp (expConst ρ * (1 + V) * Real.log (2 + k + V)) := by
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hXpos : (0 : ℝ) < 2 + (k : ℝ) + V := by linarith
  have hX1 : (1 : ℝ) ≤ 2 + (k : ℝ) + V := by linarith
  have hlog2_le_L : Real.log 2 ≤ Real.log (2 + (k : ℝ) + V) :=
    Real.log_le_log (by norm_num) (by linarith)
  set Lv := Real.log (2 + (k : ℝ) + V) with hLv_def
  have hLv_pos : 0 < Lv := lt_of_lt_of_le hlog2 hlog2_le_L
  set C3 := 2 + Real.log (5 + 2 / ρ) / Real.log 2 with hC3_def
  set C2 := (2 / ρ + 1) / Real.log 2 with hC2_def
  have hA1pos : (0 : ℝ) < 2 / ρ + 1 := by positivity
  have hα5 : (5 : ℝ) ≤ 5 + 2 / ρ := by
    have : (0 : ℝ) < 2 / ρ := by positivity
    linarith
  have hαpos : (0 : ℝ) < 5 + 2 / ρ := by linarith
  have hC3pos : 0 < C3 := by
    have hlogαpos := Real.log_pos (show (1 : ℝ) < 5 + 2 / ρ by linarith)
    rw [hC3_def]
    have := div_pos hlogαpos hlog2
    linarith
  have hC2pos : 0 < C2 := by rw [hC2_def]; exact div_pos hA1pos hlog2
  -- Upper bound for `log N` by `C3 * Lv`.
  set Nr := ((pairUniv k B).card : ℝ) + 1 with hNr_def
  have hN1 : (1 : ℝ) ≤ Nr := by
    have hnn : (0 : ℝ) ≤ ((pairUniv k B).card : ℝ) := Nat.cast_nonneg _
    rw [hNr_def]
    linarith
  have hNpos : (0 : ℝ) < Nr := by linarith
  have hQpos : (0 : ℝ) < 5 + 2 * (V / ρ) := by
    have : 0 ≤ V / ρ := div_nonneg hV hρ.le
    linarith
  have hQ5 : (5 : ℝ) ≤ 5 + 2 * (V / ρ) := by
    have : 0 ≤ V / ρ := div_nonneg hV hρ.le
    linarith
  have hBQ : 2 * (B : ℝ) + 1 ≤ 5 + 2 * (V / ρ) := by linarith
  have hU_real : ((pairUniv k B).card : ℝ) ≤ (k : ℝ) * (2 * (B : ℝ) + 1) := by
    have hU_nat := pairUniv_card_le k B
    exact_mod_cast hU_nat
  have hNP : Nr ≤ (2 + (k : ℝ) + V) * (5 + 2 * (V / ρ)) := by
    have hstep1 := mul_le_mul_of_nonneg_left hBQ hkR
    have hstep2 : (k : ℝ) * (5 + 2 * (V / ρ)) + 1 ≤
        (2 + (k : ℝ) + V) * (5 + 2 * (V / ρ)) := by
      have h2Vq := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 + V by linarith) hQpos.le
      have hring : (2 + (k : ℝ) + V) * (5 + 2 * (V / ρ)) =
          (k : ℝ) * (5 + 2 * (V / ρ)) + (2 + V) * (5 + 2 * (V / ρ)) := by ring
      linarith
    rw [hNr_def]
    linarith
  have hQα : (5 + 2 * (V / ρ)) ≤ (5 + 2 / ρ) * (2 + (k : ℝ) + V) := by
    have hring1 : (5 + 2 / ρ) * (2 + (k : ℝ) + V) =
        5 * (2 + (k : ℝ) + V) + (2 / ρ) * (2 + (k : ℝ) + V) := by ring
    have hring2 : 5 + 2 * (V / ρ) = 5 + (2 / ρ) * V := by ring
    have h5le : (5 : ℝ) ≤ 5 * (2 + (k : ℝ) + V) := by
      have h := mul_le_mul_of_nonneg_left hX1 (by norm_num : (0 : ℝ) ≤ 5)
      linarith
    have hmul := mul_le_mul_of_nonneg_left
      (show V ≤ 2 + (k : ℝ) + V by linarith) (show (0 : ℝ) ≤ 2 / ρ by positivity)
    linarith
  have hlogQ_le' : Real.log (5 + 2 * (V / ρ)) ≤
      Real.log (5 + 2 / ρ) + Lv := by
    rw [hLv_def]
    have h1 := Real.log_le_log hQpos hQα
    rw [Real.log_mul (ne_of_gt hαpos) (ne_of_gt hXpos)] at h1
    exact h1
  have hlogα_nn : (0 : ℝ) ≤ Real.log (5 + 2 / ρ) := Real.log_nonneg (by linarith)
  have hlogα_le : Real.log (5 + 2 / ρ) ≤
      (Real.log (5 + 2 / ρ) / Real.log 2) * Lv := by
    have hmul := mul_le_mul_of_nonneg_left hlog2_le_L (div_nonneg hlogα_nn hlog2.le)
    have hcancel : (Real.log (5 + 2 / ρ) / Real.log 2) * Real.log 2 =
        Real.log (5 + 2 / ρ) := div_mul_cancel₀ _ (ne_of_gt hlog2)
    linarith
  have hlogN_le : Real.log Nr ≤ C3 * Lv := by
    have h1 := Real.log_le_log hNpos hNP
    rw [Real.log_mul (ne_of_gt hXpos) (ne_of_gt hQpos)] at h1
    rw [← hLv_def] at h1
    rw [hC3_def]
    linarith
  -- Exponent for the power factor.
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hM_ubA : (M : ℝ) ≤ (2 / ρ + 1) * (1 + V) := by
    have hρ2 : (0 : ℝ) < 2 / ρ := by positivity
    have heq : 2 * V / ρ = (2 / ρ) * V := by ring
    nlinarith
  have hMexp : (M : ℝ) * Real.log Nr ≤
      ((2 / ρ + 1) * C3) * ((1 + V) * Lv) := by
    have h1 := mul_le_mul_of_nonneg_left hlogN_le hMnn
    have h2 := mul_le_mul_of_nonneg_right hM_ubA
      (mul_nonneg hC3pos.le hLv_pos.le)
    calc (M : ℝ) * Real.log Nr ≤ (M : ℝ) * (C3 * Lv) := h1
      _ ≤ ((2 / ρ + 1) * (1 + V)) * (C3 * Lv) := h2
      _ = ((2 / ρ + 1) * C3) * ((1 + V) * Lv) := by ring
  -- Exponent for the `M + 1` factor.
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hlogM1_le : Real.log ((M : ℝ) + 1) ≤ C2 * ((1 + V) * Lv) := by
    have hlog_le_M : Real.log ((M : ℝ) + 1) ≤ (M : ℝ) := by
      have := Real.log_le_sub_one_of_pos hM1pos
      linarith
    have hdiv : (1 : ℝ) ≤ Lv / Real.log 2 := by
      apply (le_div_iff₀ hlog2).mpr
      rw [one_mul]
      exact hlog2_le_L
    have hAVnn : (0 : ℝ) ≤ (2 / ρ + 1) * (1 + V) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv hAVnn
    rw [hC2_def]
    calc Real.log ((M : ℝ) + 1) ≤ (M : ℝ) := hlog_le_M
      _ ≤ (2 / ρ + 1) * (1 + V) := hM_ubA
      _ ≤ ((2 / ρ + 1) * (1 + V)) * (Lv / Real.log 2) := by
          simpa using hmul
      _ = ((2 / ρ + 1) / Real.log 2) * ((1 + V) * Lv) := by ring
  have hM1e : ((M : ℝ) + 1) ≤ Real.exp (C2 * ((1 + V) * Lv)) :=
    calc ((M : ℝ) + 1) = Real.exp (Real.log ((M : ℝ) + 1)) :=
          (Real.exp_log hM1pos).symm
      _ ≤ Real.exp (C2 * ((1 + V) * Lv)) := Real.exp_le_exp.mpr hlogM1_le
  have hNe : Nr ^ M ≤ Real.exp (((2 / ρ + 1) * C3) * ((1 + V) * Lv)) := by
    have hpow : Nr ^ M = Real.exp ((M : ℝ) * Real.log Nr) := by
      rw [Real.exp_natCast_mul, Real.exp_log hNpos]
    rw [hpow]
    exact Real.exp_le_exp.mpr hMexp
  have hCexp : C2 + (2 / ρ + 1) * C3 = expConst ρ := by
    rw [hC2_def, hC3_def]
    unfold expConst
    ring
  have hprod : ((M : ℝ) + 1) * Nr ^ M ≤
      Real.exp (expConst ρ * (1 + V) * Real.log (2 + k + V)) := by
    have hmul := mul_le_mul hM1e hNe (by positivity : (0 : ℝ) ≤ Nr ^ M)
      (Real.exp_pos _).le
    calc ((M : ℝ) + 1) * Nr ^ M
        ≤ Real.exp (C2 * ((1 + V) * Lv)) *
          Real.exp (((2 / ρ + 1) * C3) * ((1 + V) * Lv)) := hmul
      _ = Real.exp ((C2 + (2 / ρ + 1) * C3) * ((1 + V) * Lv)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ = Real.exp (expConst ρ * (1 + V) * Real.log (2 + k + V)) := by
          rw [hCexp, hLv_def]
          congr 1
          ring
  have hcardR : ((centreSet ρ k V).ncard : ℝ) ≤ ((M : ℝ) + 1) * Nr ^ M := by
    rw [hNr_def]
    exact_mod_cast hcard
  exact hcardR.trans hprod

end ListCount

open ListCount in
theorem listCount : ListCount := by
  intro ρ hρ
  refine ⟨expConst ρ, expConst_pos hρ, ?_, ?_⟩
  · intro z hz0
    exact abs_sub_follow_le hρ hz0
  · intro k V hV
    obtain ⟨M, hM_le, hM_ub⟩ : ∃ M : ℕ, 2 * V / ρ ≤ (M : ℝ) ∧
        (M : ℝ) ≤ 2 * V / ρ + 1 := by
      refine ⟨⌊2 * V / ρ⌋₊ + 1, ?_, ?_⟩
      · have h := Nat.lt_floor_add_one (2 * V / ρ)
        push_cast at h ⊢
        linarith
      · have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * V / ρ)
        push_cast
        linarith
    obtain ⟨B, hB_le, hB_ub⟩ : ∃ B : ℕ, 1 + V / ρ ≤ (B : ℝ) ∧
        (B : ℝ) < 2 + V / ρ := by
      refine ⟨⌈1 + V / ρ⌉₊, Nat.le_ceil _, ?_⟩
      · have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + V / ρ)
        linarith
    have henc := centreSet_finite_and_card_le (k := k) (B := B) (M := M) hρ hM_le hB_le
    have hfin : (centreSet ρ k V).Finite := henc.1
    have hncard := ncard_real_le_exp hρ k hV hB_ub hM_ub henc.2
    exact ⟨hfin, hncard⟩

end TetrominoDeposition.Speed
