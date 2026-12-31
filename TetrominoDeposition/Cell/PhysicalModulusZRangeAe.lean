/-
Le Chen. B09 simultaneous a.e. range bound for zRecVal on one window and pure final constant
bound for the E:tt-bins moment majorant.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusMainBlock
public import TetrominoDeposition.Cell.PhysicalModulusZTail
public import TetrominoDeposition.Cell.PhysicalModulusBinsAlg

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

lemma zRecVal_range_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ : ℝ} {B : ℝ → ℝ}
    {C_pen c_pen KZ C₀ : ℝ} {c_low a_low a t₀_low : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (ht₀ : 0 < t₀) (hC₀ : 1 ≤ C₀) (hCp : 0 < C_pen)
    (hKe : 2 ≤ c_pen * C₀) (hq : 4 * Real.exp (-(c_pen * C₀)) < 1)
    (hKZ : modKR C₀ c_low t₀ v0 a B ≤ KZ)
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    (z_param : ℝ) (wp d : Time) (htD : t₀ ≤ (d : ℝ)) :
    ∀ᵐ ω ∂P, ∀ (cs : List ℤ) (x y q : ℤ),
      Route (N ω) (marks (M ω)) wp y (Ioc wp (wp + d)) cs x q →
      |(y : ℝ) - z_param| ≤ (B (d : ℝ)) ^ 2 →
      ∀ (r : Time) (eb : Bool) (p_cut : ℤ), r ∈ Icc wp (wp + d) →
        modCutPos (N ω) (marks (M ω)) wp (wp + d) cs x y q r eb p_cut →
        ((q : ℝ) - (d : ℝ) * v0) / B (d : ℝ) +
            absC 2 * (|(p_cut : ℝ) - (y : ℝ)| / (B (d : ℝ)) ^ 2) ≤
          zRecVal KZ C₀ v0 B z_param d (dyJ d t₀ ht₀)
            (modSlab (N ω) (marks (M ω)) wp (wp + d)) := by
  have hD_pos : 0 < (d : ℝ) := by linarith
  have hLJb := dyJ_bounds d ht₀ htD
  have hC₀pos : 0 < C₀ := by linarith
  have hgoodae : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact hω.1
  have hnbadae := slab_badAll_ae_not hM hpos hmono hsqrt hIP wp d C₀ z_param
    (dyJ d t₀ ht₀) ht₀ htD hLJb.1 hCp hKe hC₀ hq
  filter_upwards [hgoodae, hnbadae] with ω hnω hnbad
  obtain ⟨hmem, hne⟩ := zIdx_spec_not_badAll C₀ v0 B z_param d
    (dyJ d t₀ ht₀) hnbad
  intro x y q cs _hRoute hyz r eb p_cut hr_in hmc
  cases hidx : zIdx C₀ v0 B z_param d (dyJ d t₀ ht₀)
      (modSlab (N ω) (marks (M ω)) wp (wp + d)) with
  | zero => exact (hne hidx).elim
  | succ k =>
      have hk_eq : zIdx C₀ v0 B z_param d (dyJ d t₀ ht₀)
          (modSlab (N ω) (marks (M ω)) wp (wp + d)) = k + 1 := hidx
      have hgoodk : modSlab (N ω) (marks (M ω)) wp (wp + d) ∈
          goodLevelSet C₀ v0 B z_param d (dyJ d t₀ ht₀) (k + 1) := by
        rw [← hk_eq]
        exact hmem
      have hzRec : zRecVal KZ C₀ v0 B z_param d (dyJ d t₀ ht₀)
          (modSlab (N ω) (marks (M ω)) wp (wp + d)) =
          KZ * ((k + 1 : ℕ) : ℝ) := by
        unfold zRecVal
        rw [hk_eq]
      have hRange := range_cut_bound (B := B) (v0 := v0) (t₀ := t₀)
        hnω (marks (M ω)) wp d hpos hmono C₀ hC₀pos k z_param (dyJ d t₀ ht₀)
        hgoodk ht₀ htD hLJb.1 hLJb.2.le hD_pos hc_low ha haa ht0_low hLow
        hyz hr_in hmc
      rw [hzRec]
      have hRa0 : 0 ≤ |(p_cut : ℝ) - (y : ℝ)| / (B (d : ℝ)) ^ 2 :=
        div_nonneg (abs_nonneg _) (pow_pos (hpos _ hD_pos) 2).le
      have hKRa : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have hmul_K := mul_le_mul_of_nonneg_right hKZ hKRa
      linarith

lemma zRecVal_tail_piece {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {v0 t₀ : ℝ} {B : ℝ → ℝ}
    {C_pen c_pen KZ C₀ : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : IntervalPenalty P N M v0 B t₀ C_pen c_pen)
    (ht₀ : 0 < t₀) (hC₀ : 1 ≤ C₀) (hCp : 0 < C_pen)
    (hKe : 2 ≤ c_pen * C₀) (hq : 4 * Real.exp (-(c_pen * C₀)) < 1)
    (hKZpos : 0 < KZ) (z_param : ℝ) (wp d : Time) (htD : t₀ ≤ (d : ℝ)) :
    ∀ h : ℝ, 1 ≤ h → P.real {ω | h < zRecVal KZ C₀ v0 B z_param d
      (dyJ d t₀ ht₀) (modSlab (N ω) (marks (M ω)) wp (wp + d))} ≤
      zTailC C_pen c_pen C₀ KZ * Real.exp (-(zTailc c_pen C₀ KZ * h)) :=
  zRecVal_tail_prob_le hM hpos hmono hsqrt hIP wp d C₀ z_param KZ
    (dyJ d t₀ ht₀) ht₀ htD (dyJ_bounds d ht₀ htD).1 hCp hKe hC₀ hq hKZpos

lemma bins_rhs_bound {m : ℕ} (hm : 1 ≤ m) {card : ℕ} (hcard : card ≤ 7 * m)
    {rowA C C₁ : ℝ} (hrowA0 : 0 ≤ rowA) (hrowAC₁ : rowA ≤ C₁) (hC₁1 : 1 ≤ C₁)
    (hC : 8 ≤ C) : (card : ℝ) * rowA ^ m + 1 ≤ C * (m : ℝ) * C₁ ^ m := by
  have hcR : (card : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast hcard
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₁m1 : (1 : ℝ) ≤ C₁ ^ m := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hC₁1 m
    simpa only [one_pow] using h
  have hrowpow : rowA ^ m ≤ C₁ ^ m := pow_le_pow_left₀ hrowA0 hrowAC₁ m
  have h1 : (card : ℝ) * rowA ^ m ≤ 7 * (m : ℝ) * C₁ ^ m :=
    mul_le_mul hcR hrowpow (pow_nonneg hrowA0 m) (by positivity)
  have hCm : (7 : ℝ) * (m : ℝ) * C₁ ^ m + 1 ≤ C * (m : ℝ) * C₁ ^ m := by
    have h8m : (8 : ℝ) ≤ C := hC
    nlinarith [mul_pos (show (0 : ℝ) < (m : ℝ) by linarith) (show (0 : ℝ) < C₁ ^ m by linarith)]
  linarith

end PhysicalModulus

end TetrominoDeposition.Cell
