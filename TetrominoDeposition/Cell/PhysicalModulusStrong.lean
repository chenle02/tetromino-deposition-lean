/-
Le Chen. B09 E:tt-strong from E:tt-bins: for fixed tau and q choose m so the piece duration
D/m gives a ratio beta with tau*beta <= c/2 and q <= theta/beta, using B08's lower ratio
bound.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusBinsClause

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

universe u

lemma strong_from_bins {v0 : ℝ} {B : ℝ → ℝ} {α : unitInterval}
    {c_low a_low t₀_low t₀ c θ C C₁ : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hc_low : 0 < c_low) (ha_low : 0 < a_low) (ht0_low_le : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    (ht₀1 : 1 ≤ t₀) (hc : 0 < c) (hθ : 0 < θ) (hC : 0 < C) (hC₁ : 0 < C₁)
    (hbins : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
        MarkedClocks α P N M →
        ∀ (m : ℕ), 1 ≤ m → ∀ (w d Dtot : Time), t₀ ≤ (d : ℝ) →
          (Dtot : ℝ) = (m : ℝ) * (d : ℝ) → ∀ τ : ℝ, 0 < τ →
          τ * (B (d : ℝ) / B (Dtot : ℝ)) ≤ c / 2 → ∀ z : ℝ,
          ∃ H : Ω → ℝ, Measurable H ∧
            (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) w Dtot v0 (B (Dtot : ℝ)) τ z →
              u ≤ H ω) ∧
            (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (Dtot : ℝ))) * H ω)) ∂P) ≤
              ENNReal.ofReal (C * (m : ℝ) * C₁ ^ m)) :
    ∀ (τ q : ℝ), 0 < τ → 0 < q → ∃ Cs ts : ℝ, 0 < Cs ∧ 1 ≤ ts ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        ∀ (z : ℝ) (w D : Time), ts ≤ (D : ℝ) → ∃ H : Ω → ℝ,
          Measurable H ∧
          (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) w D v0 (B (D : ℝ)) τ z →
            u ≤ H ω) ∧
          (∫⁻ ω, ENNReal.ofReal (Real.exp (q * H ω)) ∂P) ≤ ENNReal.ofReal Cs := by
  have ht₀ : 0 < t₀ := lt_of_lt_of_le one_pos ht₀1
  intro τ q hτ hq
  let rb := min (c * c_low / (4 * τ)) (θ * c_low / (2 * q))
  have hA1 : 0 < c * c_low / (4 * τ) := by positivity
  have hA2 : 0 < θ * c_low / (2 * q) := by positivity
  have hrb_pos : 0 < rb := lt_min hA1 hA2
  have hrb_le1 : rb ≤ c * c_low / (4 * τ) := min_le_left _ _
  have hrb_le2 : rb ≤ θ * c_low / (2 * q) := min_le_right _ _
  let R := rb ^ ((1 : ℝ) / a_low)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hrb_pos _
  let Kbig := max (1 / R) (1 / t₀)
  have hKbig_pos : 0 < Kbig := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / R) (le_max_left _ _)
  let m : ℕ := max 1 ⌈Kbig⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hKbig_m : Kbig ≤ (m : ℝ) := by
    have hceil : Kbig ≤ (⌈Kbig⌉₊ : ℝ) := Nat.le_ceil Kbig
    have hceil_le : ⌈Kbig⌉₊ ≤ m := le_max_right _ _
    have hcast : (⌈Kbig⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hceil_le
    exact le_trans hceil hcast
  have hRm : 1 / R ≤ (m : ℝ) :=
    le_trans (le_max_left _ _) hKbig_m
  have h1m_le_R : (1 : ℝ) / (m : ℝ) ≤ R := by
    have h1 : (1 : ℝ) ≤ R * (m : ℝ) := by
      have := (div_le_iff₀ hR_pos).mp hRm
      linarith
    apply (div_le_iff₀ hmR_pos).mpr
    linarith
  have hpow_le : ((1 : ℝ) / (m : ℝ)) ^ a_low ≤ rb := by
    have h1 : ((1 : ℝ) / (m : ℝ)) ^ a_low ≤ R ^ a_low :=
      Real.rpow_le_rpow (by positivity) h1m_le_R ha_low.le
    have h2 : R ^ a_low = rb := by
      show (rb ^ ((1 : ℝ) / a_low)) ^ a_low = rb
      rw [← Real.rpow_mul hrb_pos.le, one_div, inv_mul_cancel₀ (ne_of_gt ha_low), Real.rpow_one]
    rwa [h2] at h1

  refine ⟨1 + C * (m : ℝ) * C₁ ^ m, (m : ℝ) * t₀, ?_, ?_, ?_⟩
  · have hposC : 0 < C * (m : ℝ) * C₁ ^ m :=
      mul_pos (mul_pos hC (by linarith)) (pow_pos hC₁ m)
    linarith
  · have hmul := mul_le_mul hmR1 ht₀1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ (m : ℝ))
    simpa only [one_mul] using hmul

  intro Ω _instMS P _instP N M hM z w D htsD
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by
    have hm_t0 : t₀ ≤ (m : ℝ) * t₀ := by nlinarith [ht₀1, hmR1]
    linarith
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith
  let d : Time := ⟨(D : ℝ) / (m : ℝ), by positivity⟩
  have hd_coe : (d : ℝ) = (D : ℝ) / (m : ℝ) := rfl
  have htd : t₀ ≤ (d : ℝ) := by
    rw [hd_coe]
    apply (le_div_iff₀ hmR_pos).mpr
    nlinarith [htsD]
  have hDtot : (D : ℝ) = (m : ℝ) * (d : ℝ) := by
    rw [hd_coe]
    field_simp [ne_of_gt hmR_pos]
  have hd_le_D : (d : ℝ) ≤ (D : ℝ) := by
    rw [hd_coe]
    apply (div_le_iff₀ hmR_pos).mpr
    nlinarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    rw [hd_coe]
    exact div_pos hD0 hmR_pos
  have hs_le_t0 : (d : ℝ) / (D : ℝ) = (1 : ℝ) / (m : ℝ) := by
    rw [hd_coe]
    field_simp [ne_of_gt hD0, ne_of_gt hmR_pos]
  have hLow_s : t₀_low ≤ (d : ℝ) := le_trans ht0_low_le htd
  have hLow_ratio : c_low * ((D : ℝ) / (d : ℝ)) ^ a_low ≤ B (D : ℝ) / B (d : ℝ) :=
    hLow (d : ℝ) (D : ℝ) hLow_s hd_le_D
  have hβ_bound : B (d : ℝ) / B (D : ℝ) ≤ (1 / c_low) * ((1 : ℝ) / (m : ℝ)) ^ a_low := by
    have hbr := b_ratio_lower_le (a := a_low) (a₀ := a_low) hpos hc_low ha_low (le_refl a_low)
      hd0 hd_le_D (by
        apply (div_le_iff₀ hD0).mpr
        simpa only [one_mul] using hd_le_D) hLow_ratio
    rwa [hs_le_t0] at hbr
  have hβ0 : 0 < B (d : ℝ) / B (D : ℝ) :=
    div_pos (hpos _ hd0) (hpos _ hD0)
  have hβ_rb : B (d : ℝ) / B (D : ℝ) ≤ (1 / c_low) * rb :=
    le_trans hβ_bound (mul_le_mul_of_nonneg_left hpow_le (by positivity))

  have hτβ : τ * (B (d : ℝ) / B (D : ℝ)) ≤ c / 2 := by
    have h1 : τ * (B (d : ℝ) / B (D : ℝ)) ≤ τ * ((1 / c_low) * rb) :=
      mul_le_mul_of_nonneg_left hβ_rb hτ.le
    have h2 : rb ≤ c * c_low / (4 * τ) := hrb_le1
    have h3 : τ * ((1 / c_low) * rb) ≤ τ * ((1 / c_low) * (c * c_low / (4 * τ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / c_low)) hτ.le
    have heq : τ * ((1 / c_low) * (c * c_low / (4 * τ))) = c / 4 := by
      field_simp [ne_of_gt hc_low, ne_of_gt hτ]
    rw [heq] at h3
    exact le_trans (le_trans h1 h3) (by linarith : c / 4 ≤ c / 2)

  have hqβ : q ≤ θ / (B (d : ℝ) / B (D : ℝ)) := by
    apply (le_div_iff₀ hβ0).mpr
    have h1 : q * (B (d : ℝ) / B (D : ℝ)) ≤ q * ((1 / c_low) * rb) :=
      mul_le_mul_of_nonneg_left hβ_rb hq.le
    have h2 : rb ≤ θ * c_low / (2 * q) := hrb_le2
    have h3 : q * ((1 / c_low) * rb) ≤ q * ((1 / c_low) * (θ * c_low / (2 * q))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / c_low)) hq.le
    have heq : q * ((1 / c_low) * (θ * c_low / (2 * q))) = θ / 2 := by
      field_simp [ne_of_gt hc_low, ne_of_gt hq]
    rw [heq] at h3
    exact le_trans (le_trans h1 h3) (by linarith : θ / 2 ≤ θ)

  obtain ⟨H, hHm, hHdom, hHint⟩ := hbins Ω P N M hM m hm1 w d D htd hDtot τ hτ hτβ z
  refine ⟨H, hHm, hHdom, ?_⟩
  have hpoint : ∀ ω : Ω, ENNReal.ofReal (Real.exp (q * H ω)) ≤
      ENNReal.ofReal 1 + ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (D : ℝ))) * H ω)) := by
    intro ω
    rw [← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 0 (H ω) with hH | hH
    · have hmul := mul_le_mul_of_nonneg_right hqβ hH
      have hexp := Real.exp_le_exp.mpr hmul
      linarith [Real.exp_pos ((θ / (B (d : ℝ) / B (D : ℝ))) * H ω)]
    · have hqH : q * H ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le hH
      have hexp : Real.exp (q * H ω) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hqH
      linarith [Real.exp_pos ((θ / (B (d : ℝ) / B (D : ℝ))) * H ω)]
  have hint := lintegral_mono_ae (μ := P)
    (f := fun ω => ENNReal.ofReal (Real.exp (q * H ω)))
    (g := fun ω => ENNReal.ofReal 1 +
      ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (D : ℝ))) * H ω)))
    (Filter.Eventually.of_forall hpoint)
  have hmeas_g : Measurable (fun ω : Ω => ENNReal.ofReal 1 +
      ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (D : ℝ))) * H ω))) :=
    (measurable_const.ennreal_ofReal).add
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hHm)).ennreal_ofReal)
  rw [lintegral_add_left (by exact measurable_const.ennreal_ofReal)
      (fun ω => ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (D : ℝ))) * H ω)))] at hint
  have hone : (∫⁻ _ω : Ω, ENNReal.ofReal 1 ∂P) = ENNReal.ofReal 1 := by
    simp [lintegral_const]
  rw [hone] at hint
  have hCpow0 : (0 : ℝ) ≤ C * (m : ℝ) * C₁ ^ m :=
    (mul_pos (mul_pos hC (by linarith)) (pow_pos hC₁ m)).le
  have hfin : ENNReal.ofReal 1 + ENNReal.ofReal (C * (m : ℝ) * C₁ ^ m) =
      ENNReal.ofReal (1 + C * (m : ℝ) * C₁ ^ m) :=
    (ENNReal.ofReal_add zero_le_one hCpow0).symm
  refine le_trans hint ?_
  exact le_trans (add_le_add le_rfl hHint) (le_of_eq hfin)

end PhysicalModulus

end TetrominoDeposition.Cell
