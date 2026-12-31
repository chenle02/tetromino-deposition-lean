module
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeJump
public import TetrominoDeposition.Exchange.PriceIdentity.CoresBridge
public import TetrominoDeposition.Exchange.PriceIdentity.TotalWinCount

@[expose] public section
noncomputable section
universe u
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical
namespace TetrominoDeposition.Exchange.PriceIdentity
open Graphical Cell PriceTable

set_option maxHeartbeats 1600000 in
theorem priceLengthIdentity : PriceLengthIdentity.{u} := by
  classical
  intro α hα Ω _ P _ N B ζ good hMC hG n hn l hlj
  have hH0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 + ζ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hhor : ((((n : ℝ) ^ (1 + ζ)).toNNReal : Time) : ℝ) = (n : ℝ) ^ (1 + ζ) := Real.coe_toNNReal _ hH0
  have hg : ∀ᵐ ω ∂P, Graphical.good (N ω) := by
    filter_upwards [hG.2.1] with ω hω
    exact hG.2.2.1 ω hω
  have hg_full : ∀ᵐ ω ∂P, Graphical.good (N ω) ∧ exactDepth (N ω) := search_event hMC.1
  filter_upwards [tiePrices_ae l] with bp hbp
  have hRpos_ne := rTot_pos_ne_top hMC hg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp hbp
  have hRpos_true_bal := rTot_true_balance hMC hg (((n : ℝ) ^ (1 + ζ)).toNNReal)
    ((n : ℝ) ^ (1 + ζ)) hhor l bp hbp hlj
  have hLPfalse : lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) false =
      lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fneg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) false := by
    rw [lTot_Fpos_mecke hMC, lTot_Fneg_mecke hMC,
      rTot_false_balance hMC hg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp hbp hlj]
  have hLPtrue : lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) true =
      lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fneg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) true +
        ENNReal.ofReal (α : ℝ) * Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp := by
    rw [lTot_Fpos_mecke hMC, lTot_Fneg_mecke hMC, intensity_true_eq_ofReal α, hRpos_true_bal, mul_add]
  have hLPne : (∑ m : Bool, lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) m) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro m _
    exact lTot_Fpos_ne_top hMC hg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp hbp m
  have hLNne : (∑ m : Bool, lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fneg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) m) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro m _
    exact lTot_Fneg_ne_top hMC hg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp hbp m
  have hLPbal : (∑ m : Bool, lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) m) =
      (∑ m : Bool, lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fneg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) m) +
        ENNReal.ofReal (α : ℝ) * Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp := by
    rw [bool_sum_eq (fun m => lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) m),
      bool_sum_eq (fun m => lTot P N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (fun a => Fneg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) m),
      hLPfalse, hLPtrue]
    exact (add_assoc _ _ _).symm
  have hLPeq := lTot_sum_eq_jumpTotal_pos hMC hg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp
  have hLNeq := lTot_sum_eq_jumpTotal_neg hMC hg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp
  have hLPlint_ne : (∫⁻ ω, jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P) ≠ ⊤ := by
    rw [← hLPeq]; exact hLPne
  have hLNlint_ne : (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P) ≠ ⊤ := by
    rw [← hLNeq]; exact hLNne
  have hDTne : Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp ≠ ⊤ := by
    have hle : Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp ≤
        (∑' a : ℤ, rInt (N := N) (B := B) P (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a true) := by
      rw [hRpos_true_bal]
      exact le_add_left le_rfl
    intro htop
    apply hRpos_ne true
    have h1 : (⊤ : ℝ≥0∞) ≤ (∑' a : ℤ, rInt (N := N) (B := B) P (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a true) := by
      rw [← htop]
      exact hle
    exact le_antisymm le_top h1
  have hDTscaled_ne : ENNReal.ofReal (α : ℝ) * Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDTne
  have hPT_int : (∫⁻ ω, jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P) =
      (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P) +
        ENNReal.ofReal (α : ℝ) * Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp := by
    rw [← hLPeq, ← hLNeq]
    exact hLPbal
  have hJT1_aem : AEMeasurable (fun ω => jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp) P := by
    have hm : AEMeasurable (fun ω => (∑ m : Bool, ∑' a : ℤ,
        lSum N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a m ω)) P := by
      apply aemeasurable_finsetSum_gen Finset.univ
      intro m _
      exact AEMeasurable.tsum (fun a => lSum_aemeasurable hMC (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fpos_meas (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a m)
    apply hm.congr
    have hall : ∀ᵐ ω ∂P, ∀ a : ℤ, ∀ m : Bool,
        lSum N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fpos (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a m ω =
          ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal)),
            ENNReal.ofReal (ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal) k) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) :=
      ae_all_iff.mpr (fun a : ℤ => ae_all_iff.mpr (fun m : Bool => lSum_fpos_ae hg _ l bp a m))
    filter_upwards [hall] with ω hK
    simp_rw [hK]
    simp only [jumpTotal, one_mul]
    exact (tsum_bool_comm (fun m a =>
      ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal)),
        ENNReal.ofReal (ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal) k) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a))).symm
  have hJTm_aem : AEMeasurable (fun ω => jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp) P := by
    have hm : AEMeasurable (fun ω => (∑ m : Bool, ∑' a : ℤ,
        lSum N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fneg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a m ω)) P := by
      apply aemeasurable_finsetSum_gen Finset.univ
      intro m _
      exact AEMeasurable.tsum (fun a => lSum_aemeasurable hMC (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fneg_meas (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a m)
    apply hm.congr
    have hall : ∀ᵐ ω ∂P, ∀ a : ℤ, ∀ m : Bool,
        lSum N B (((n : ℝ) ^ (1 + ζ)).toNNReal) (Fneg (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) a m ω =
          ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal)),
            ENNReal.ofReal (-ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal) k) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a) :=
      ae_all_iff.mpr (fun a : ℤ => ae_all_iff.mpr (fun m : Bool => lSum_fneg_ae hg _ l bp a m))
    filter_upwards [hall] with ω hK
    simp_rw [hK]
    simp only [jumpTotal, neg_one_mul]
    exact (tsum_bool_comm (fun m a =>
      ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal)),
        ENNReal.ofReal (-ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) (((n : ℝ) ^ (1 + ζ)).toNNReal) k) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp a))).symm
  have hI1 : (∫⁻ ω, ENNReal.ofReal ((jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp).toReal) ∂P) =
      ∫⁻ ω, jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hg_full] with ω hω
    exact ENNReal.ofReal_toReal (gBase_change_totals (b := B ω) (bp := bp) (l := l) hω.1 hω.2 hbp).1
  have hIm : (∫⁻ ω, ENNReal.ofReal ((jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp).toReal) ∂P) =
      ∫⁻ ω, jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hg_full] with ω hω
    exact ENNReal.ofReal_toReal (gBase_change_totals (b := B ω) (bp := bp) (l := l) hω.1 hω.2 hbp).2.1
  have hf1_int : Integrable (fun ω => (jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp).toReal) P := by
    refine ⟨ENNReal.measurable_toReal.comp_aemeasurable hJT1_aem |>.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg))).mpr
    rw [hI1]
    exact lt_top_iff_ne_top.mpr hLPlint_ne
  have hfm_int : Integrable (fun ω => (jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp).toReal) P := by
    refine ⟨ENNReal.measurable_toReal.comp_aemeasurable hJTm_aem |>.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg))).mpr
    rw [hIm]
    exact lt_top_iff_ne_top.mpr hLNlint_ne
  have hmean2 : PriceIdentity.meanChange P N B ((n : ℝ) ^ (1 + ζ)) l bp =
      (∫⁻ ω, jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P).toReal -
        (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P).toReal := by
    unfold meanChange
    calc (∫ ω, (gBase (N ω) (B ω) ((n : ℝ) ^ (1 + ζ)).toNNReal ((n : ℝ) ^ (1 + ζ)).toNNReal l bp -
          gBase (N ω) (B ω) 0 ((n : ℝ) ^ (1 + ζ)).toNNReal l bp) ∂P)
        = ∫ ω, ((jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp).toReal -
            (jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp).toReal) ∂P := by
          apply integral_congr_ae
          filter_upwards [hg_full] with ω hω
          exact (gBase_change_totals (b := B ω) (bp := bp) (l := l) hω.1 hω.2 hbp).2.2
      _ = _ := by
        rw [integral_sub hf1_int hfm_int,
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg)) hf1_int.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg)) hfm_int.aestronglyMeasurable,
          hI1, hIm]
  have hLT_real : (∫⁻ ω, jumpTotal 1 (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P).toReal =
      (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l bp ∂P).toReal +
        (α : ℝ) * (Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp).toReal := by
    have h := congrArg ENNReal.toReal hPT_int
    rw [ENNReal.toReal_add hLNlint_ne hDTscaled_ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal α.property.1] at h
    exact h
  have hmc_final : PriceIdentity.meanChange P N B ((n : ℝ) ^ (1 + ζ)) l bp =
      (α : ℝ) * (Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp).toReal := by
    rw [hmean2, hLT_real]
    ring
  constructor
  · rw [hmc_final]
    exact mul_nonneg hα.le ENNReal.toReal_nonneg
  · rw [hmc_final]
    have hof : ENNReal.ofReal (α : ℝ) * Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp =
        ENNReal.ofReal ((α : ℝ) * (Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp).toReal) := by
      rw [ENNReal.ofReal_mul α.property.1, ENNReal.ofReal_toReal hDTne]
    have hLHS : ENNReal.ofReal (α : ℝ) * (∫⁻ r in Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
        ∫⁻ ω, (∑' z : ℤ, lengthDens N B ((n : ℝ) ^ (1 + ζ)) l bp r z ω) ∂P) =
        ENNReal.ofReal (α : ℝ) * Dtot P N B ((n : ℝ) ^ (1 + ζ)) l bp := by
      rfl
    exact hLHS.trans hof

end TetrominoDeposition.Exchange.PriceIdentity

namespace TetrominoDeposition.Exchange

theorem priceGeneratorCore : PriceGeneratorCore.{u} :=
  priceGeneratorCore_of_cut (priceCutIdentity_of_length PriceIdentity.priceLengthIdentity)

theorem priceIdentitySupply : PriceIdentitySupply.{u} :=
  priceIdentitySupply_of_cores firstMeetingCount priceGeneratorCore

end TetrominoDeposition.Exchange
