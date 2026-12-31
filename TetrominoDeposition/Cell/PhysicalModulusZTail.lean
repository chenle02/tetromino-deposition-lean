/-
Le Chen. B09 exponential tail bound on the slab Z variable and a.s. avoidance of the badAll
fallback set.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusGoodSet
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

lemma dyLen_level_ge {D : Time} (hD_pos : 0 < (D : ℝ)) {j J : ℕ} (hj : j ≤ J) :
    (dyLen D J : ℝ) ≤ (dyLen D j : ℝ) := by
  rw [dyLen_coe, dyLen_coe]
  apply (div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) J)
    (pow_pos (by norm_num : (0 : ℝ) < 2) j)).mpr
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) hD_pos.le

lemma slab_not_goodLevel_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ : ℝ} {B : ℝ → ℝ} {C_pen c_pen : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ z : ℝ) (J : ℕ) (N_lvl : ℕ)
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hCp : 0 < C_pen) (hKe : 2 ≤ c_pen * C₀) (hC₀ : 1 ≤ C₀)
    (hq : 4 * Real.exp (-(c_pen * C₀)) < 1) (hN1 : 1 ≤ N_lvl) :
    P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∉
        goodLevelSet C₀ v0 B z D J N_lvl} ≤
      badTailConst C_pen c_pen C₀ *
        Real.exp (-((c_pen * C₀) * ((N_lvl : ℕ) : ℝ))) := by
  obtain ⟨n, hNe⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_lvl ≠ 0)
  subst N_lvl
  have hset : {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∉
      goodLevelSet C₀ v0 B z D J (n + 1)} =
      allBadΩ (fun ω : Ω => modSlab (N ω) (marks (M ω)) w (w + D))
        C₀ ((n + 1 : ℕ) : ℝ) v0 B z D J := by
    have hgood : goodLevelSet C₀ v0 B z D J (n + 1) =
        (badRec C₀ ((n + 1 : ℕ) : ℝ) v0 B z D J)ᶜ := rfl
    rw [hgood]
    rw [← preimage_badRec_eq_allBadΩ]
    ext ω
    simp
  rw [hset]
  apply allBad_prob_le hM hpos hmono hsqrt hIP w D C₀ ((n + 1 : ℕ) : ℝ) z J
    ht₀ htD hLJ hCp hKe hC₀ _ hq
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  push_cast
  linarith

lemma slab_badAll_ae_not {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ : ℝ} {B : ℝ → ℝ} {C_pen c_pen : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ z : ℝ) (J : ℕ)
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hCp : 0 < C_pen) (hKe : 2 ≤ c_pen * C₀) (hC₀ : 1 ≤ C₀)
    (hq : 4 * Real.exp (-(c_pen * C₀)) < 1) :
    ∀ᵐ ω ∂P, modSlab (N ω) (marks (M ω)) w (w + D) ∉
      badAllSet C₀ v0 B z D J := by
  have hKexp_pos : 0 < c_pen * C₀ := by linarith
  have hKexp1 : 1 ≤ c_pen * C₀ := by linarith
  have hbound : ∀ n : ℕ, P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
      badAllSet C₀ v0 B z D J} ≤
      badTailConst C_pen c_pen C₀ * Real.exp (-(n : ℝ)) := by
    intro n
    have hsub : {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        badAllSet C₀ v0 B z D J} ⊆
        {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∉
          goodLevelSet C₀ v0 B z D J (n + 1)} := by
      intro ω hω
      have hω' : modSlab (N ω) (marks (M ω)) w (w + D) ∈
          ⋂ (n : ℕ), (goodLevelSet C₀ v0 B z D J (n + 1))ᶜ := by
        simpa [badAllSet] using hω
      have hn := Set.mem_iInter.mp hω' n
      have hgoal : modSlab (N ω) (marks (M ω)) w (w + D) ∉
          goodLevelSet C₀ v0 B z D J (n + 1) := by
        simpa using hn
      simpa using hgoal
    have hmono_m := measureReal_mono (μ := P) hsub
    have hp1 := slab_not_goodLevel_prob_le hM hpos hmono hsqrt hIP w D C₀ z J
      (n + 1) ht₀ htD hLJ hCp hKe hC₀ hq (by omega)
    have hexp_le : Real.exp (-((c_pen * C₀) * (((n + 1 : ℕ) : ℕ) : ℝ))) ≤
        Real.exp (-(n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hKexp1 (by
        have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
      push_cast at hm ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_le (badTailConst_pos hCp hq).le
    exact le_trans (le_trans hmono_m hp1) hmul
  have hg : Tendsto (fun n : ℕ =>
      badTailConst C_pen c_pen C₀ * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hconst : Tendsto (fun _ : ℕ => badTailConst C_pen c_pen C₀) atTop
        (𝓝 (badTailConst C_pen c_pen C₀)) := tendsto_const_nhds
    have hprod := hconst.mul h1
    simpa using hprod
  have hP_le0 : P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
      badAllSet C₀ v0 B z D J} ≤ 0 := by
    have hc : Tendsto (fun _ : ℕ => P.real {ω : Ω | modSlab (N ω) (marks (M ω))
        w (w + D) ∈ badAllSet C₀ v0 B z D J}) atTop
        (𝓝 (P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
          badAllSet C₀ v0 B z D J})) := tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hc hg
      (by filter_upwards [] with n; exact hbound n)
  have hP_real0 : P.real {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
      badAllSet C₀ v0 B z D J} = 0 := le_antisymm hP_le0 measureReal_nonneg
  have hP_meas : P {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
      badAllSet C₀ v0 B z D J} = 0 := by
    rw [measureReal_def] at hP_real0
    have hne : P {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
        badAllSet C₀ v0 B z D J} ≠ ∞ := measure_ne_top P _
    rcases (ENNReal.toReal_eq_zero_iff _).mp hP_real0 with h | h
    · exact h
    · exact absurd h hne
  rw [ae_iff]
  have hset : {ω : Ω | ¬ (modSlab (N ω) (marks (M ω)) w (w + D) ∉
      badAllSet C₀ v0 B z D J)} = {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∈
      badAllSet C₀ v0 B z D J} := by
    ext ω
    simp
  rw [hset]
  exact hP_meas

def zTailC (C_pen c_pen C₀ KZ : ℝ) : ℝ :=
  max (badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀))
    (Real.exp (((c_pen * C₀) / KZ) * KZ)) + 1

def zTailc (c_pen C₀ KZ : ℝ) : ℝ := (c_pen * C₀) / KZ

lemma zTailC_pos {C_pen c_pen C₀ KZ : ℝ} (hCp : 0 < C_pen)
    (hq : 4 * Real.exp (-(c_pen * C₀)) < 1) : 0 < zTailC C_pen c_pen C₀ KZ := by
  have hA : 0 < badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀) :=
    mul_pos (badTailConst_pos hCp hq) (Real.exp_pos _)
  have hm : badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀) ≤
      max (badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀))
        (Real.exp (((c_pen * C₀) / KZ) * KZ)) := le_max_left _ _
  unfold zTailC
  linarith

lemma zTailc_pos {c_pen C₀ KZ : ℝ} (hKexp : 0 < c_pen * C₀) (hKZ : 0 < KZ) :
    0 < zTailc c_pen C₀ KZ := by
  unfold zTailc
  exact div_pos hKexp hKZ

lemma zRecVal_tail_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ : ℝ} {B : ℝ → ℝ} {C_pen c_pen : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (w D : Time) (C₀ z KZ : ℝ) (J : ℕ)
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hCp : 0 < C_pen) (hKe : 2 ≤ c_pen * C₀) (hC₀ : 1 ≤ C₀)
    (hq : 4 * Real.exp (-(c_pen * C₀)) < 1) (hKZ : 0 < KZ) :
    ∀ h : ℝ, 1 ≤ h →
      P.real {ω : Ω | h < zRecVal KZ C₀ v0 B z D J
        (modSlab (N ω) (marks (M ω)) w (w + D))} ≤
        zTailC C_pen c_pen C₀ KZ * Real.exp (-(zTailc c_pen C₀ KZ * h)) := by
  intro h hh
  have hKexp_pos : 0 < c_pen * C₀ := by linarith
  have hc_pos : 0 < zTailc c_pen C₀ KZ := zTailc_pos hKexp_pos hKZ
  have hC_pos : 0 < zTailC C_pen c_pen C₀ KZ := zTailC_pos hCp hq
  have hrecsub := zRecVal_tail_subset (KZ := KZ) (C₀ := C₀) hKZ v0 B z D J hh
  obtain ⟨M_idx, hMidx_def⟩ : ∃ n : ℕ, n = ⌊h / KZ⌋₊ := ⟨_, rfl⟩
  rw [← hMidx_def] at hrecsub
  have hsub : {ω : Ω | h < zRecVal KZ C₀ v0 B z D J
      (modSlab (N ω) (marks (M ω)) w (w + D))} ⊆
      {ω : Ω | modSlab (N ω) (marks (M ω)) w (w + D) ∉
        goodLevelSet C₀ v0 B z D J M_idx} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hrecsub hω
  have hmono_p := measureReal_mono (μ := P) hsub
  by_cases hN1 : 1 ≤ M_idx
  · have hp_fail := slab_not_goodLevel_prob_le hM hpos hmono hsqrt hIP w D C₀ z J
      M_idx ht₀ htD hLJ hCp hKe hC₀ hq hN1
    have hlt := Nat.lt_floor_add_one (h / KZ)
    rw [← hMidx_def, div_eq_mul_inv] at hlt
    have hNle : h * KZ⁻¹ - 1 ≤ ((M_idx : ℕ) : ℝ) := by linarith
    have hmulK := mul_le_mul_of_nonneg_left hNle hKexp_pos.le
    have hexp_le : -((c_pen * C₀) * ((M_idx : ℕ) : ℝ)) ≤
        (c_pen * C₀) + -((zTailc c_pen C₀ KZ) * h) := by
      unfold zTailc
      rw [div_eq_mul_inv]
      linarith
    have hexp_bound : Real.exp (-((c_pen * C₀) * ((M_idx : ℕ) : ℝ))) ≤
        Real.exp (c_pen * C₀) * Real.exp (-(zTailc c_pen C₀ KZ * h)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_le
    have hmul1 := mul_le_mul_of_nonneg_left hexp_bound
      (badTailConst_pos hCp hq).le
    have hC1 : badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀) ≤
        zTailC C_pen c_pen C₀ KZ := by
      unfold zTailC
      have hm : badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀) ≤
          max (badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀))
            (Real.exp (((c_pen * C₀) / KZ) * KZ)) := le_max_left _ _
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hC1
      (Real.exp_pos (-(zTailc c_pen C₀ KZ * h))).le
    linarith
  · have hM0eq : M_idx = 0 := by omega
    have hprob1 : P.real {ω : Ω | h < zRecVal KZ C₀ v0 B z D J
        (modSlab (N ω) (marks (M ω)) w (w + D))} ≤ 1 := measureReal_le_one
    have hlt := Nat.lt_floor_add_one (h / KZ)
    rw [← hMidx_def, hM0eq] at hlt
    simp only [Nat.cast_zero, zero_add] at hlt
    have hhKZ : h < KZ := by
      have h1 := (div_lt_iff₀ hKZ).mp hlt
      linarith
    have hm := mul_le_mul_of_nonneg_left (le_of_lt hhKZ) hc_pos.le
    have hexp_le2 : -(zTailc c_pen C₀ KZ * KZ) ≤ -(zTailc c_pen C₀ KZ * h) := by
      linarith
    have hexpC := Real.exp_le_exp.mpr hexp_le2
    have hC2 : Real.exp (zTailc c_pen C₀ KZ * KZ) ≤ zTailC C_pen c_pen C₀ KZ := by
      unfold zTailC
      have hmr : Real.exp (((c_pen * C₀) / KZ) * KZ) ≤
          max (badTailConst C_pen c_pen C₀ * Real.exp (c_pen * C₀))
            (Real.exp (((c_pen * C₀) / KZ) * KZ)) := le_max_right _ _
      have hceq : zTailc c_pen C₀ KZ * KZ = ((c_pen * C₀) / KZ) * KZ := by
        unfold zTailc
        ring
      rw [hceq]
      linarith
    have hmul := mul_le_mul hC2 hexpC (Real.exp_pos _).le hC_pos.le
    have hprod_one : Real.exp (zTailc c_pen C₀ KZ * KZ) *
        Real.exp (-(zTailc c_pen C₀ KZ * KZ)) = 1 := by
      simp [← Real.exp_add]
    rw [hprod_one] at hmul
    exact le_trans hprob1 hmul

end PhysicalModulus

end TetrominoDeposition.Cell
