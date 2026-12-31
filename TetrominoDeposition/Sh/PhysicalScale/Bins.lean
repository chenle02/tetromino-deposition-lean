/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofBins.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Factors
public import TetrominoDeposition.Sh.PhysicalScale.Dominate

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

universe u

lemma bins_clause {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}
    (hM : Clocks P N) {B : ℝ → ℝ}
    {v0 t₀ KZ C₀ C_pen c_pen c_low a_low a t₀_low C c θ C₁ : ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (hsqrt : ∀ s t : ℝ, 0 < s → s ≤ t → B t / B s ≤ Real.sqrt (t / s))
    (hIP : WindowTail P N v0 B t₀ C_pen c_pen)
    (ht₀ : 0 < t₀) (hC₀ : 1 ≤ C₀) (hCp : 0 < C_pen)
    (hKe : 2 ≤ c_pen * C₀) (hq : 4 * Real.exp (-(c_pen * C₀)) < 1)
    (hKZpos : 0 < KZ) (hKZ_R : modKR C₀ c_low t₀ v0 a B ≤ KZ)
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low) (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    (hθ : 0 < θ) (hθcz : θ < zTailc c_pen C₀ KZ)
    (hc_le : c ≤ absC 2)
    (hrowAC₁ : modBinsRowA C_pen c_pen C₀ KZ θ ≤ C₁) (hC₁1 : 1 ≤ C₁) (hC8 : 8 ≤ C) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (w d Dtot : Time), t₀ ≤ (d : ℝ) →
      (Dtot : ℝ) = (m : ℝ) * (d : ℝ) → ∀ τ : ℝ, 0 < τ →
      τ * (B (d : ℝ) / B (Dtot : ℝ)) ≤ c / 2 → ∀ z : ℝ,
      ∃ H : Ω → ℝ, Measurable H ∧
        (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ sqModObjSet (N ω) PhysicalScale.M w Dtot v0 (B (Dtot : ℝ)) τ z →
          u ≤ H ω) ∧
        (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (Dtot : ℝ))) * H ω)) ∂P) ≤
          ENNReal.ofReal (C * (m : ℝ) * C₁ ^ m) := by
  intro m hm w d Dtot htd hDtot τ hτ htau z
  have hd0 : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le ht₀ htd
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hDtot0 : (0 : ℝ) < (Dtot : ℝ) := by
    rw [hDtot]
    exact mul_pos (by linarith) hd0
  have hBd : 0 < B (d : ℝ) := hpos _ hd0
  have hBD : 0 < B (Dtot : ℝ) := hpos _ hDtot0
  have hβ0 : 0 < B (d : ℝ) / B (Dtot : ℝ) := div_pos hBd hBD
  have hq0 : 0 < θ / (B (d : ℝ) / B (Dtot : ℝ)) := div_pos hθ hβ0
  have htau' : τ * (B (d : ℝ) / B (Dtot : ℝ)) ≤ absC 2 / 2 :=
    le_trans htau (by linarith)
  have hWm_ratio : (B (Dtot : ℝ)) ^ 2 / (B (d : ℝ)) ^ 2 ≤ (m : ℝ) := by
    have hD_le : (d : ℝ) ≤ (Dtot : ℝ) := by
      rw [hDtot]
      have h1 := mul_le_mul_of_nonneg_right hmR hd0.le
      simpa only [one_mul] using h1
    have hdivDm : (Dtot : ℝ) / (d : ℝ) = (m : ℝ) :=
      (div_eq_iff (ne_of_gt hd0)).mpr hDtot
    rw [← hdivDm]
    exact b_sq_ratio_le hpos hsqrt hd0 hD_le

  let Cz := zTailC C_pen c_pen C₀ KZ
  let cz := zTailc c_pen C₀ KZ
  let D0exp := expMomentBound Cz cz θ
  let κ := θ * (absC 2 / 2)
  let rowA := modBinsRowA C_pen c_pen C₀ KZ θ
  have hCz : 0 < Cz := zTailC_pos hCp hq
  have hcz : 0 < cz := zTailc_pos (by linarith [hKe] : 0 < c_pen * C₀) hKZpos
  have hκ : 0 < κ := mul_pos hθ
    (div_pos (absC_pos (by norm_num : (0 : ℝ) < 2)) (by norm_num : (0 : ℝ) < 2))
  have hD0exp : 0 < D0exp := expMomentBound_pos hCz hθ hθcz
  have hrowA0 : 0 < rowA := binsRowA_pos hκ hD0exp

  let card := (firstLabelSet ((B (Dtot : ℝ)) ^ 2) ((B (d : ℝ)) ^ 2)).card
  have hcard : card ≤ 7 * m :=
    firstLabelSet_card_le (pow_nonneg hBD.le 2) (pow_pos hBd 2) hm hWm_ratio

  let S : Ω → ℝ≥0∞ := fun ω =>
    ∑ prev ∈ firstLabelSet ((B (Dtot : ℝ)) ^ 2) ((B (d : ℝ)) ^ 2),
      ∑' v : Fin m → ℤ, (∏ j ∈ Finset.range m,
        sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
          (m - 1 - j) (pseq prev v j) (vfun v j)
          (modSlab (N ω) PhysicalScale.M (gridT w d (m - 1 - j))
            (gridT w d (m - 1 - j + 1))))

  have hfac_meas : ∀ (prev : ℤ) (v : Fin m → ℤ) (j : ℕ),
      Measurable (fun ω : Ω => sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
        (m - 1 - j) (pseq prev v j) (vfun v j)
        (modSlab (N ω) PhysicalScale.M (gridT w d (m - 1 - j))
          (gridT w d (m - 1 - j + 1)))) :=
    fun prev v j => sqBinsFactorG_measurable.comp
      ((measurable_modSlab_pair _ _).comp (hM.1.prodMk (measurable_const (a := PhysicalScale.M))))
  have hinner_meas : ∀ prev : ℤ, Measurable (fun ω : Ω =>
      ∑' v : Fin m → ℤ, (∏ j ∈ Finset.range m,
        sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
          (m - 1 - j) (pseq prev v j) (vfun v j)
          (modSlab (N ω) PhysicalScale.M (gridT w d (m - 1 - j))
            (gridT w d (m - 1 - j + 1))))) :=
    fun prev => Measurable.tsum (fun v =>
      Finset.measurable_prod _ (fun j _ => hfac_meas prev v j))
  have hS_meas : Measurable S :=
    Finset.measurable_sum _ (fun prev _ => hinner_meas prev)

  have hTail : ∀ (p : ℕ) (a : ℤ), ∀ h : ℝ, 1 ≤ h →
      P.real {ω | h < sqZRecVal KZ C₀ v0 B (zLab z ((B (d : ℝ)) ^ 2) a) d
        (dyJ d t₀ ht₀) (modSlab (N ω) PhysicalScale.M (gridT w d p)
          (gridT w d p + d))} ≤ Cz * Real.exp (-(cz * h)) :=
    fun p a => zRecVal_tail_piece hM hpos hmono hsqrt hIP ht₀ hC₀ hCp hKe hq hKZpos
      (zLab z ((B (d : ℝ)) ^ 2) a) (gridT w d p) d htd

  have hprev_int : ∀ prev : ℤ,
      (∫⁻ ω, (∑' v : Fin m → ℤ, (∏ j ∈ Finset.range m,
        sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
          (m - 1 - j) (pseq prev v j) (vfun v j)
          (modSlab (N ω) PhysicalScale.M (gridT w d (m - 1 - j))
            (gridT w d (m - 1 - j + 1))))) ∂P) ≤
        ENNReal.ofReal (rowA ^ m) := by
    intro prev
    have hmeas_v : ∀ v : Fin m → ℤ, AEMeasurable (fun ω : Ω =>
        ∏ j ∈ Finset.range m,
          sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
            (m - 1 - j) (pseq prev v j) (vfun v j)
            (modSlab (N ω) PhysicalScale.M (gridT w d (m - 1 - j))
              (gridT w d (m - 1 - j + 1)))) P :=
      fun v => (Finset.measurable_prod _ (fun j _ => hfac_meas prev v j)).aemeasurable
    rw [lintegral_tsum hmeas_v]
    have hstep1 : (∑' v : Fin m → ℤ, ∫⁻ ω,
        (∏ j ∈ Finset.range m,
          sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
            (m - 1 - j) (pseq prev v j) (vfun v j)
            (modSlab (N ω) PhysicalScale.M (gridT w d (m - 1 - j))
              (gridT w d (m - 1 - j + 1)))) ∂P) ≤
        ∑' v : Fin m → ℤ, cprod (binsChainF κ D0exp) m prev v :=
      tsum_le_tsum (fun v => bins_chainProd_lintegral_le hM hCz hcz hθ hθcz hTail m prev v)
    have hrow : ∀ (j : ℕ) (k : ℤ), ∑' b : ℤ, binsChainF κ D0exp j k b ≤
        ENNReal.ofReal rowA :=
      fun j k => binsChainF_row_le hκ hD0exp j k
    have hstep2 := chainT_le m (binsChainF κ D0exp) (ENNReal.ofReal rowA) hrow prev
    have hpow : (ENNReal.ofReal rowA) ^ m = ENNReal.ofReal (rowA ^ m) :=
      (ENNReal.ofReal_pow hrowA0.le m).symm
    exact le_trans hstep1 (le_trans hstep2 (le_of_eq hpow))

  have hSint : (∫⁻ ω, S ω ∂P) ≤ ENNReal.ofReal (binsBfin rowA card m) := by
    have hsum_le : (∫⁻ ω, S ω ∂P) ≤
        ∑ _prev ∈ firstLabelSet ((B (Dtot : ℝ)) ^ 2) ((B (d : ℝ)) ^ 2),
          ENNReal.ofReal (rowA ^ m) := by
      rw [show (∫⁻ ω, S ω ∂P) = ∫⁻ ω,
          (∑ prev ∈ firstLabelSet ((B (Dtot : ℝ)) ^ 2) ((B (d : ℝ)) ^ 2),
            ∑' v : Fin m → ℤ, (∏ j ∈ Finset.range m,
              sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z ((B (d : ℝ)) ^ 2) (absC 2 / 2)
                (m - 1 - j) (pseq prev v j) (vfun v j)
                (modSlab (N ω) PhysicalScale.M (gridT w d (m - 1 - j))
                  (gridT w d (m - 1 - j + 1))))) ∂P from rfl]
      rw [lintegral_finset_sum_all _ _ (fun prev => hinner_meas prev)]
      exact Finset.sum_le_sum (fun prev _ => hprev_int prev)
    have hconst_eq : (∑ _prev ∈ firstLabelSet ((B (Dtot : ℝ)) ^ 2) ((B (d : ℝ)) ^ 2),
          ENNReal.ofReal (rowA ^ m)) = ENNReal.ofReal (binsBfin rowA card m) := by
      unfold binsBfin card
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow hrowA0.le]
      congr 1
      simp [ENNReal.ofReal_natCast]
    exact le_trans hsum_le (le_of_eq hconst_eq)

  have hBfin0 : 0 ≤ binsBfin rowA card m :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrowA0.le m)

  have hdom : ∀ᵐ ω ∂P, ∀ u : ℝ,
      u ∈ sqModObjSet (N ω) PhysicalScale.M w Dtot v0 (B (Dtot : ℝ)) τ z →
      ENNReal.ofReal (Real.exp ((θ / (B (d : ℝ) / B (Dtot : ℝ))) * u)) ≤ S ω := by
    have hAE : ∀ᵐ ω ∂P, ∀ (p : ℕ) (k : ℤ),
        ∀ (cs : List ℤ) (x y q : ℤ),
          word (N ω) PhysicalScale.M (gridT w d p) y
            (Ioc (gridT w d p) (gridT w d p + d)) cs x q →
          |(y : ℝ) - zLab z ((B (d : ℝ)) ^ 2) k| ≤ (B (d : ℝ)) ^ 2 →
          ∀ (r : Time) (eb : Bool) (p_cut : ℤ),
            r ∈ Icc (gridT w d p) (gridT w d p + d) →
            sqModCutPos (N ω) PhysicalScale.M (gridT w d p) (gridT w d p + d)
              cs x y q r eb p_cut →
            ((q : ℝ) - (d : ℝ) * v0) / B (d : ℝ) +
                absC 2 * (|(p_cut : ℝ) - (y : ℝ)| / (B (d : ℝ)) ^ 2) ≤
              sqZRecVal KZ C₀ v0 B (zLab z ((B (d : ℝ)) ^ 2) k) d (dyJ d t₀ ht₀)
                (modSlab (N ω) PhysicalScale.M (gridT w d p) (gridT w d p + d)) := by
      refine (ae_all_iff).mpr (fun p => (ae_all_iff).mpr (fun k => ?_))
      exact zRecVal_range_ae hM hpos hmono hsqrt hIP ht₀ hC₀ hCp hKe hq hKZ_R
        hc_low ha haa ht0_low hLow (zLab z ((B (d : ℝ)) ^ 2) k) (gridT w d p) d htd
    filter_upwards [hAE] with ω hω u hu
    exact bins_pointwise_dom ht₀ hθ hpos hsqrt hm htd hDtot hτ htau' z hω hu

  obtain ⟨H, hHm, hHdom, hHint⟩ := majorant_from_ENN S hS_meas hq0 hBfin0 hSint
    (fun ω => sqModObjSet (N ω) PhysicalScale.M w Dtot v0 (B (Dtot : ℝ)) τ z) hdom
  refine ⟨H, hHm, hHdom, le_trans hHint (ENNReal.ofReal_le_ofReal ?_)⟩
  exact bins_rhs_bound hm hcard hrowA0.le hrowAC₁ hC₁1 hC8

end Modulus

end TetrominoDeposition.Sh.PhysicalScale
