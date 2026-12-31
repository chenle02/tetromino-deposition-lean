/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofRange.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Dyadic
public import TetrominoDeposition.Sh.PhysicalScale.Motion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Modulus

open Cell Endgame Function Cell.PhysicalScaleRatio Cell.PhysicalModulus
open scoped ENNReal Classical

lemma zRecVal_range_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {v0 t₀ : ℝ} {B : ℝ → ℝ}
    {C_pen c_pen KZ C₀ : ℝ} {c_low a_low a t₀_low : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : WindowTail P N v0 B t₀ C_pen c_pen)
    (ht₀ : 0 < t₀) (hC₀ : 1 ≤ C₀) (hCp : 0 < C_pen)
    (hKe : 2 ≤ c_pen * C₀) (hq : 4 * Real.exp (-(c_pen * C₀)) < 1)
    (hKZ : modKR C₀ c_low t₀ v0 a B ≤ KZ)
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    (z_param : ℝ) (wp d : Time) (htD : t₀ ≤ (d : ℝ)) :
    ∀ᵐ ω ∂P, ∀ (cs : List ℤ) (x y q : ℤ),
      word (N ω) PhysicalScale.M wp y (Ioc wp (wp + d)) cs x q →
      |(y : ℝ) - z_param| ≤ (B (d : ℝ)) ^ 2 →
      ∀ (r : Time) (eb : Bool) (p_cut : ℤ), r ∈ Icc wp (wp + d) →
        sqModCutPos (N ω) PhysicalScale.M wp (wp + d) cs x y q r eb p_cut →
        ((q : ℝ) - (d : ℝ) * v0) / B (d : ℝ) +
            absC 2 * (|(p_cut : ℝ) - (y : ℝ)| / (B (d : ℝ)) ^ 2) ≤
          sqZRecVal KZ C₀ v0 B z_param d (dyJ d t₀ ht₀)
            (modSlab (N ω) PhysicalScale.M wp (wp + d)) := by
  have hD_pos : 0 < (d : ℝ) := by linarith
  have hLJb := dyJ_bounds d ht₀ htD
  have hC₀pos : 0 < C₀ := by linarith
  have hgoodae : ∀ᵐ ω ∂P, good (N ω) := by
    filter_upwards [search_event hM] with ω hω
    exact hω.1
  have hnbadae := slab_badAll_ae_not hM hpos hmono hsqrt hIP wp d C₀ z_param
    (dyJ d t₀ ht₀) ht₀ htD hLJb.1 hCp hKe hC₀ hq
  filter_upwards [hgoodae, hnbadae] with ω hnω hnbad
  obtain ⟨hmem, hne⟩ := sqZIdx_spec_not_badAll C₀ v0 B z_param d
    (dyJ d t₀ ht₀) hnbad
  intro x y q cs _hRoute hyz r eb p_cut hr_in hmc
  cases hidx : sqZIdx C₀ v0 B z_param d (dyJ d t₀ ht₀)
      (modSlab (N ω) PhysicalScale.M wp (wp + d)) with
  | zero => exact (hne hidx).elim
  | succ k =>
      have hk_eq : sqZIdx C₀ v0 B z_param d (dyJ d t₀ ht₀)
          (modSlab (N ω) PhysicalScale.M wp (wp + d)) = k + 1 := hidx
      have hgoodk : modSlab (N ω) PhysicalScale.M wp (wp + d) ∈
          sqGoodLevelSet C₀ v0 B z_param d (dyJ d t₀ ht₀) (k + 1) := by
        rw [← hk_eq]
        exact hmem
      have hzRec : sqZRecVal KZ C₀ v0 B z_param d (dyJ d t₀ ht₀)
          (modSlab (N ω) PhysicalScale.M wp (wp + d)) =
          KZ * ((k + 1 : ℕ) : ℝ) := by
        unfold sqZRecVal
        rw [hk_eq]
      have hRange := sqRange_cut_bound (B := B) (v0 := v0) (t₀ := t₀)
        hnω PhysicalScale.M wp d hpos hmono C₀ hC₀pos k z_param (dyJ d t₀ ht₀)
        hgoodk ht₀ htD hLJb.1 hLJb.2.le hD_pos hc_low ha haa ht0_low hLow
        hyz hr_in hmc
      rw [hzRec]
      have hRa0 : 0 ≤ |(p_cut : ℝ) - (y : ℝ)| / (B (d : ℝ)) ^ 2 :=
        div_nonneg (abs_nonneg _) (pow_pos (hpos _ hD_pos) 2).le
      have hKRa : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have hmul_K := mul_le_mul_of_nonneg_right hKZ hKRa
      linarith

lemma zRecVal_tail_piece {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {v0 t₀ : ℝ} {B : ℝ → ℝ}
    {C_pen c_pen KZ C₀ : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : WindowTail P N v0 B t₀ C_pen c_pen)
    (ht₀ : 0 < t₀) (hC₀ : 1 ≤ C₀) (hCp : 0 < C_pen)
    (hKe : 2 ≤ c_pen * C₀) (hq : 4 * Real.exp (-(c_pen * C₀)) < 1)
    (hKZpos : 0 < KZ) (z_param : ℝ) (wp d : Time) (htD : t₀ ≤ (d : ℝ)) :
    ∀ h : ℝ, 1 ≤ h → P.real {ω | h < sqZRecVal KZ C₀ v0 B z_param d
      (dyJ d t₀ ht₀) (modSlab (N ω) PhysicalScale.M wp (wp + d))} ≤
      zTailC C_pen c_pen C₀ KZ * Real.exp (-(zTailc c_pen C₀ KZ * h)) :=
  zRecVal_tail_prob_le hM hpos hmono hsqrt hIP wp d C₀ z_param KZ
    (dyJ d t₀ ht₀) ht₀ htD (dyJ_bounds d ht₀ htD).1 hCp hKe hC₀ hq hKZpos

lemma main_block_F {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {v : ℝ → ℝ} {B : ℝ → ℝ}
    {C_pen c_pen KZ c C t₀ C₀ : ℝ} {c_low a_low a t₀_low : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : WindowTail P N (v 0) B t₀ C_pen c_pen)
    (ht₀ : 0 < t₀) (hC₀ : 1 ≤ C₀) (hCp : 0 < C_pen)
    (hKe : 2 ≤ c_pen * C₀) (hq : 4 * Real.exp (-(c_pen * C₀)) < 1)
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    (hKZpos : 0 < KZ) (hCpos : 0 < C) (_hcpos : 0 < c)
    (hKZ_R : modKR C₀ c_low t₀ (v 0) a B ≤ KZ)
    (hKZ_M : modKM C₀ c_low t₀ (v 0) a B ≤ KZ)
    (hcR : c ≤ absC 2) (hcM : c ≤ absC (modKxM c_low a t₀))
    (hc_tail : c ≤ zTailc c_pen C₀ KZ) (hC_tail : zTailC C_pen c_pen C₀ KZ ≤ C) :
    ∃ F : ℝ → Time → Time → (Counts × Marks) → ℝ,
      (∀ z w D, Measurable (F z w D)) ∧
      (∀ (z : ℝ) (w D : Time), ∀ ω, 0 ≤ F z w D (modSlab (N ω) PhysicalScale.M w (w + D))) ∧
      (∀ (h : ℝ), 1 ≤ h → ∀ (z : ℝ) (w D : Time), t₀ ≤ (D : ℝ) →
        P.real {ω | h < F z w D (modSlab (N ω) PhysicalScale.M w (w + D))} ≤
          C * Real.exp (-(c * h))) ∧
      (∀ (z : ℝ) (w D : Time), t₀ ≤ (D : ℝ) →
        ∀ᵐ ω ∂P, ∀ (x y q : ℤ) (cs : List ℤ),
          word (N ω) PhysicalScale.M w y (Ioc w (w + D)) cs x q →
          |(y : ℝ) - z| ≤ (B (D : ℝ)) ^ 2 →
          (∀ (r : Time) (e : Bool) (p : ℤ), r ∈ Icc w (w + D) →
            sqModCutPos (N ω) PhysicalScale.M w (w + D) cs x y q r e p →
            ((q : ℝ) - (D : ℝ) * (v 0)) / B (D : ℝ) +
                c * (|(p : ℝ) - (y : ℝ)| / (B (D : ℝ)) ^ 2) ≤
              F z w D (modSlab (N ω) PhysicalScale.M w (w + D))) ∧
          (∀ (r₁ r₂ : Time) (e₁ e₂ : Bool) (p₁ p₂ : ℤ),
            r₁ ∈ Icc w (w + D) → r₂ ∈ Icc w (w + D) →
            modBackAge w D r₁ ≤ modBackAge w D r₂ →
            sqModCutPos (N ω) PhysicalScale.M w (w + D) cs x y q r₁ e₁ p₁ →
            sqModCutPos (N ω) PhysicalScale.M w (w + D) cs x y q r₂ e₂ p₂ →
            ((q : ℝ) - (D : ℝ) * (v 0)) / B (D : ℝ) +
                c * (|(p₂ : ℝ) - (p₁ : ℝ)| /
                  ((B (D : ℝ)) ^ 2 *
                    ((modBackAge w D r₂ - modBackAge w D r₁ + 1) / (D : ℝ)) ^ a)) ≤
              F z w D (modSlab (N ω) PhysicalScale.M w (w + D)))) := by
  refine ⟨fun z w D => sqZRecVal KZ C₀ (v 0) B z D (dyJ D t₀ ht₀), ?_, ?_, ?_, ?_⟩
  · intro z w D
    exact sqZRecVal_measurable KZ C₀ (v 0) B z D (dyJ D t₀ ht₀)
  · intro z w D ω
    exact sqZRecVal_nonneg hKZpos.le C₀ (v 0) B z D (dyJ D t₀ ht₀)
      (modSlab (N ω) PhysicalScale.M w (w + D))
  · intro h hh z w D htD
    have hD_pos : 0 < (D : ℝ) := by linarith
    have hLJb := dyJ_bounds D ht₀ htD
    have htail := zRecVal_tail_prob_le (B := B) (v0 := v 0) (t₀ := t₀)
      (C_pen := C_pen) (c_pen := c_pen) hM hpos hmono hsqrt hIP w D C₀ z KZ
      (dyJ D t₀ ht₀) ht₀ htD hLJb.1 hCp hKe hC₀ hq hKZpos h hh
    have hexp_le : Real.exp (-(zTailc c_pen C₀ KZ * h)) ≤
        Real.exp (-(c * h)) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hc_tail (by linarith : (0 : ℝ) ≤ h)
      linarith
    have hmulC := mul_le_mul hC_tail hexp_le (Real.exp_pos _).le hCpos.le
    exact le_trans htail hmulC
  · intro z w D htD
    have hD_pos : 0 < (D : ℝ) := by linarith
    have hLJb := dyJ_bounds D ht₀ htD
    have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hC₀
    have hgoodae : ∀ᵐ ω ∂P, good (N ω) := by
      filter_upwards [search_event hM] with ω hω
      exact hω.1
    have hnbadae := slab_badAll_ae_not hM hpos hmono hsqrt hIP w D C₀ z
      (dyJ D t₀ ht₀) ht₀ htD hLJb.1 hCp hKe hC₀ hq
    filter_upwards [hgoodae, hnbadae] with ω hnω hnbad
    obtain ⟨hmem, hne⟩ := sqZIdx_spec_not_badAll C₀ (v 0) B z D
      (dyJ D t₀ ht₀) hnbad
    intro x y q cs _hRoute hyz
    cases hidx : sqZIdx C₀ (v 0) B z D (dyJ D t₀ ht₀)
        (modSlab (N ω) PhysicalScale.M w (w + D)) with
    | zero =>
        exact (hne hidx).elim
    | succ k =>
        have hk_eq : sqZIdx C₀ (v 0) B z D (dyJ D t₀ ht₀)
            (modSlab (N ω) PhysicalScale.M w (w + D)) = k + 1 := hidx
        have hgoodk : modSlab (N ω) PhysicalScale.M w (w + D) ∈
            sqGoodLevelSet C₀ (v 0) B z D (dyJ D t₀ ht₀) (k + 1) := by
          rw [← hk_eq]
          exact hmem
        have hzRec : sqZRecVal KZ C₀ (v 0) B z D (dyJ D t₀ ht₀)
            (modSlab (N ω) PhysicalScale.M w (w + D)) =
            KZ * ((k + 1 : ℕ) : ℝ) := by
          unfold sqZRecVal
          rw [hk_eq]
        have hA0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
        constructor
        · intro r eb p hr_in hmc
          have hRange := sqRange_cut_bound (B := B) (v0 := v 0) (t₀ := t₀)
            hnω PhysicalScale.M w D hpos hmono C₀ hC₀pos k z (dyJ D t₀ ht₀)
            hgoodk ht₀ htD hLJb.1 hLJb.2.le hD_pos hc_low ha haa ht0_low hLow
            hyz hr_in hmc
          rw [hzRec]
          have hRa0 : 0 ≤ |(p : ℝ) - (y : ℝ)| / (B (D : ℝ)) ^ 2 :=
            div_nonneg (abs_nonneg _) (pow_pos (hpos _ hD_pos) 2).le
          have hmul_c := mul_le_mul_of_nonneg_right hcR hRa0
          have hmul_K := mul_le_mul_of_nonneg_right hKZ_R hA0
          linarith
        · intro r₁ r₂ e₁ e₂ p₁ p₂ hr₁ hr₂ hage hmc₁ hmc₂
          have hMot := motion_cut_bound (B := B) (v0 := v 0) (t₀ := t₀)
            hnω w D hpos hmono C₀ hC₀pos k z (dyJ D t₀ ht₀)
            hgoodk ht₀ htD hLJb.1 hLJb.2.le hD_pos hc_low ha haa ht0_low hLow
            hyz hr₁ hr₂ hage hmc₁ hmc₂
          rw [hzRec]
          have hΔB0 : 0 ≤ modBackAge w D r₂ - modBackAge w D r₁ := by linarith
          have hbaseR : 0 < (modBackAge w D r₂ - modBackAge w D r₁ + 1) / (D : ℝ) :=
            div_pos (by linarith) hD_pos
          have hrpos := Real.rpow_pos_of_pos hbaseR a
          have hW2 : 0 < (B (D : ℝ)) ^ 2 := pow_pos (hpos _ hD_pos) 2
          have hXm0 : 0 ≤ |(p₂ : ℝ) - (p₁ : ℝ)| /
              ((B (D : ℝ)) ^ 2 * ((modBackAge w D r₂ - modBackAge w D r₁ + 1) / (D : ℝ)) ^ a) :=
            div_nonneg (abs_nonneg _) (mul_pos hW2 hrpos).le
          have hmul_c := mul_le_mul_of_nonneg_right hcM hXm0
          have hmul_K := mul_le_mul_of_nonneg_right hKZ_M hA0
          linarith

end Modulus

end TetrominoDeposition.Sh.PhysicalScale
