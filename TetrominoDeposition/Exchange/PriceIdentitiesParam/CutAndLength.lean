/-
Cut, length and square price identities at an explicit horizon H for
`priceFamilyP` and `GoodSetP` (adapts X02 proofs to horizon `H` and `GoodSetP`).
-/
module

public import TetrominoDeposition.Exchange.PriceIdentitiesParam.SampleFacts
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeJumpClose

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

universe u

namespace PriceIdentity

namespace D1

open TetrominoDeposition.Exchange.D1

open Exchange

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {W : ℕ → ℝ} {g : ℝ}
  {horFn : ℕ → ℝ} {slackCap siteCap : ℕ → ℝ → ℝ} {cell : ℝ} {good : Set Ω}

omit [IsProbabilityMeasure P] in
lemma priceDensP_meas (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    {H : ℝ} (hH : 0 ≤ H) (l : Ordered.Offers) : Measurable (priceDensP N B good H l) := by
  have hproj : Measurable (fun q : (Cut × Ω) × ℝ => q.1.2) := by fun_prop
  have hN' : Measurable (fun q : (Cut × Ω) × ℝ => N q.1.2) := hMC.1.1.comp hproj
  have hB' : Measurable (fun q : (Cut × Ω) × ℝ => B q.1.2) := hMC.2.1.comp hproj
  have hS : MeasurableSet {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} := hGP.1.preimage hproj
  have hg : ∀ q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good}, Graphical.good (N q.1.2) :=
    fun q hq => hGP.2.2.1 q.1.2 hq
  have hr : Measurable (fun q : (Cut × Ω) × ℝ => H - q.1.1.1) := by fun_prop
  have hb : Measurable (fun q : (Cut × Ω) × ℝ => q.2) := by fun_prop
  have ho : Measurable (fun q : (Cut × Ω) × ℝ => q.1.1) := by fun_prop
  have hset := PriceTable.priceSet_measJ hN' hB' hr hb ho H (Real.coe_toNNReal H hH) hH l hS hg
  have hm := PriceTable.priceIntMod hN' hB' hr hb ho H.toNNReal H (Real.coe_toNNReal H hH) hH l hS hg
  have he : priceDensP N B good H l =
      {q : (Cut × Ω) × ℝ | q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} ∧
        q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal H.toNNReal l q.1.1}.indicator
        (fun q => ENNReal.ofReal (hm.val q)) := by
    funext q
    by_cases hq : q.1.2 ∈ good ∧ q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2)
        (H - q.1.1.1).toNNReal H.toNNReal l q.1.1
    · rw [indicator_of_mem (show q ∈ {q : (Cut × Ω) × ℝ | q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} ∧
        q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal H.toNNReal l q.1.1} from hq)]
      rw [priceDensP, ite_eq_left hq, ← hm.eq q hq.1]
    · rw [indicator_of_notMem (show q ∉ {q : (Cut × Ω) × ℝ | q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} ∧
        q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal H.toNNReal l q.1.1} from hq)]
      rw [priceDensP, ite_eq_right hq]
  rw [he]
  exact (ENNReal.measurable_ofReal.comp hm.meas).indicator hset

omit [IsProbabilityMeasure P] in
lemma ofReal_sample_priceP (hGP : GoodSetP P N B horFn good) (n : ℕ) (l : Ordered.Offers)
    (o : Cut) (ω : Ω) (hw : ω ∈ good) (hhor0 : 0 ≤ horFn n) :
    ENNReal.ofReal (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω) =
      ∫⁻ bp in PriceSample.priceSet (N ω) (B ω) ((horFn n - o.1)).toNNReal
          ((horFn n).toNNReal) l o,
        ENNReal.ofReal (PriceSample.priceInt (N ω) (B ω) ((horFn n - o.1)).toNNReal
          ((horFn n).toNNReal) l o bp) ∂volume := by
  have hhr0 : (0 : ℝ) ≤ horFn n := hhor0
  have hhor : ((horFn n).toNNReal : ℝ) = horFn n := Real.coe_toNNReal _ hhr0
  have hval : ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω =
      if ω ∈ good then
        ∫ bp in PriceSample.priceSet (N ω) (B ω) (horFn n - o.1).toNNReal
            ((horFn n).toNNReal) l o,
          PriceSample.priceInt (N ω) (B ω) (horFn n - o.1).toNNReal
            ((horFn n).toNNReal) l o bp
      else 0 := by
    rfl
  rw [hval, ite_eq_left hw]
  exact ofReal_priceInt_setInt (l := l) (o := o) (hGP.2.2.1 ω hw) hhor hhr0

omit [IsProbabilityMeasure P] in
lemma ofReal_priceP (hGP : GoodSetP P N B horFn good) (n : ℕ) (l : Ordered.Offers)
    (o : Cut) (ω : Ω) (hhor0 : 0 ≤ horFn n) :
    ENNReal.ofReal (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω) =
      ∫⁻ bp, priceDensP N B good (horFn n) l ((o, ω), bp) := by
  have hH : (0:ℝ) ≤ horFn n := hhor0
  by_cases hw : ω ∈ good
  · have hs := (PriceTable.price_section_meas (b := B ω) (l := l) (o := o) (hGP.2.2.1 ω hw)
      ((horFn n) - o.1) _ (Real.coe_toNNReal _ hH) hH).1
    rw [ofReal_sample_priceP hGP n l o ω hw hhor0, ← lintegral_indicator hs]
    refine lintegral_congr fun bp => ?_
    simp only [priceDensP, hw, true_and, indicator_apply]
  · have h0 : ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω = 0 := ite_eq_right hw
    simp [h0, priceDensP, hw]

lemma price_integralP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (n : ℕ) (l : Ordered.Offers) (hhor0 : 0 ≤ horFn n)
    (hfin : ∫⁻ bp, ∫⁻ o, ∫⁻ ω, priceDensP N B good (horFn n) l ((o, ω), bp)
      ∂P ∂cuts (α : ℝ) (horFn n) ≠ ⊤) :
    ∫ o, ∫ ω, ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω ∂P
        ∂cuts (α : ℝ) (horFn n) =
      (∫⁻ bp, ∫⁻ o, ∫⁻ ω, priceDensP N B good (horFn n) l ((o, ω), bp)
        ∂P ∂cuts (α : ℝ) (horFn n)).toReal := by
  have hH : (0:ℝ) ≤ horFn n := hhor0
  have hd := priceDensP_meas hMC hGP hH l
  have hp := price_measP (W := W) (g := g) (slackCap := slackCap) (siteCap := siteCap) (cell := cell) (horFn := horFn) hMC hGP n l hH
  let L : Cut → ℝ≥0∞ := fun o =>
    ∫⁻ ω, ENNReal.ofReal (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω) ∂P
  have hL : Measurable L := (ENNReal.measurable_ofReal.comp hp).lintegral_prod_right'
  have hin (o : Cut) : ∫ ω, ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).price o ω ∂P =
      (L o).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => price_nonnegP n l o ω)
      (hp.comp measurable_prodMk_left).aestronglyMeasurable
  have hswap : ∫⁻ o, L o ∂cuts (α : ℝ) (horFn n) =
      ∫⁻ bp, ∫⁻ o, ∫⁻ ω, priceDensP N B good (horFn n) l ((o, ω), bp)
        ∂P ∂cuts (α : ℝ) (horFn n) := by
    have h1 : ∫⁻ o, L o ∂cuts (α : ℝ) (horFn n) =
        ∫⁻ x, (∫⁻ bp : ℝ, priceDensP N B good (horFn n) l (x, bp))
          ∂((cuts (α : ℝ) (horFn n)).prod P) := by
      rw [lintegral_prod _ hd.lintegral_prod_right'.aemeasurable]
      exact lintegral_congr fun o => lintegral_congr fun ω => ofReal_priceP hGP n l o ω hH
    rw [h1, lintegral_lintegral_swap (f := fun x bp =>
      priceDensP N B good (horFn n) l (x, bp)) hd.aemeasurable]
    exact lintegral_congr fun bp => lintegral_prod _ (hd.comp measurable_prodMk_right).aemeasurable
  simp only [hin]
  rw [integral_toReal hL.aemeasurable (ae_lt_top hL (hswap ▸ hfin)), hswap]

lemma total_by_lengthP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    {H : ℝ} (hH : 0 ≤ H) (l : Ordered.Offers) (bp : ℝ) :
    ∫⁻ o, ∫⁻ ω, priceDensP N B good H l ((o, ω), bp) ∂P ∂cuts (α : ℝ) H =
      ENNReal.ofReal (α : ℝ) *
        ∫⁻ r in Ioo (0 : ℝ) H, ∫⁻ ω, (∑' z : ℤ, lengthDensP N B H l bp r z ω) ∂P := by
  have hD : Measurable (fun q : Cut × Ω => priceDensP N B good H l (q, bp)) :=
    Measurable.comp (g := priceDensP N B good H l) (f := fun q : Cut × Ω => (q, bp))
      (priceDensP_meas hMC hGP hH l) (by fun_prop)
  rw [cuts_lintegral (F := fun o => ∫⁻ ω, priceDensP N B good H l ((o, ω), bp) ∂P)
    hD.lintegral_prod_right', lintegral_reflect]
  congr 1
  refine lintegral_congr fun r => ?_
  have hs : ∀ z : ℤ, AEMeasurable (fun ω => priceDensP N B good H l (((H - r, z), ω), bp)) P :=
    fun z => (Measurable.comp (g := fun q : Cut × Ω => priceDensP N B good H l (q, bp))
      (f := fun ω : Ω => (((H - r, z) : Cut), ω)) hD (by fun_prop)).aemeasurable
  rw [← lintegral_tsum hs]
  refine lintegral_congr_ae ?_
  filter_upwards [hGP.2.1] with ω hω
  refine tsum_congr fun z => ?_
  simp only [priceDensP, lengthDensP, sub_sub_cancel, hω, true_and]

lemma lengthIdentity_at (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hα : 0 < (α : ℝ)) (H : ℝ) (hH0 : 0 ≤ H) (l : Ordered.Offers) (hlj : ∀ k : Fin l.size, l.site k < l.j) :
    ∀ᵐ bp : ℝ, 0 ≤ meanChangeP P N B H l bp ∧
      ENNReal.ofReal (α : ℝ) * ∫⁻ r in Ioo (0 : ℝ) H,
        ∫⁻ ω, (∑' z : ℤ, lengthDensP N B H l bp r z ω) ∂P =
        ENNReal.ofReal (meanChangeP P N B H l bp) := by
  have hhor : (((H).toNNReal : Time) : ℝ) = H := Real.coe_toNNReal _ hH0
  have hg : ∀ᵐ ω ∂P, Graphical.good (N ω) := by
    filter_upwards [hGP.2.1] with ω hω
    exact hGP.2.2.1 ω hω
  have hg_full : ∀ᵐ ω ∂P, Graphical.good (N ω) ∧ exactDepth (N ω) := search_event hMC.1
  filter_upwards [tiePrices_ae l] with bp hbp
  have hRpos_ne := rTot_pos_ne_top hMC hg ((H).toNNReal) l bp hbp
  have hRpos_true_bal := rTot_true_balance hMC hg ((H).toNNReal)
    (H) hhor l bp hbp hlj
  have hLPfalse : lTot P N B ((H).toNNReal) (fun a => Fpos ((H).toNNReal) l bp a) false =
      lTot P N B ((H).toNNReal) (fun a => Fneg ((H).toNNReal) l bp a) false := by
    rw [lTot_Fpos_mecke hMC, lTot_Fneg_mecke hMC,
      rTot_false_balance hMC hg ((H).toNNReal) l bp hbp hlj]
  have hLPtrue : lTot P N B ((H).toNNReal) (fun a => Fpos ((H).toNNReal) l bp a) true =
      lTot P N B ((H).toNNReal) (fun a => Fneg ((H).toNNReal) l bp a) true +
        ENNReal.ofReal (α : ℝ) * Dtot P N B (H) l bp := by
    rw [lTot_Fpos_mecke hMC, lTot_Fneg_mecke hMC, intensity_true_eq_ofReal α, hRpos_true_bal, mul_add]
  have hLPne : (∑ m : Bool, lTot P N B ((H).toNNReal) (fun a => Fpos ((H).toNNReal) l bp a) m) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro m _
    exact lTot_Fpos_ne_top hMC hg ((H).toNNReal) l bp hbp m
  have hLNne : (∑ m : Bool, lTot P N B ((H).toNNReal) (fun a => Fneg ((H).toNNReal) l bp a) m) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.2
    intro m _
    exact lTot_Fneg_ne_top hMC hg ((H).toNNReal) l bp hbp m
  have hLPbal : (∑ m : Bool, lTot P N B ((H).toNNReal) (fun a => Fpos ((H).toNNReal) l bp a) m) =
      (∑ m : Bool, lTot P N B ((H).toNNReal) (fun a => Fneg ((H).toNNReal) l bp a) m) +
        ENNReal.ofReal (α : ℝ) * Dtot P N B (H) l bp := by
    rw [bool_sum_eq (fun m => lTot P N B ((H).toNNReal) (fun a => Fpos ((H).toNNReal) l bp a) m),
      bool_sum_eq (fun m => lTot P N B ((H).toNNReal) (fun a => Fneg ((H).toNNReal) l bp a) m),
      hLPfalse, hLPtrue]
    exact (add_assoc _ _ _).symm
  have hLPeq := lTot_sum_eq_jumpTotal_pos hMC hg ((H).toNNReal) l bp
  have hLNeq := lTot_sum_eq_jumpTotal_neg hMC hg ((H).toNNReal) l bp
  have hLPlint_ne : (∫⁻ ω, jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp ∂P) ≠ ⊤ := by
    rw [← hLPeq]; exact hLPne
  have hLNlint_ne : (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp ∂P) ≠ ⊤ := by
    rw [← hLNeq]; exact hLNne
  have hDTne : Dtot P N B (H) l bp ≠ ⊤ := by
    have hle : Dtot P N B (H) l bp ≤
        (∑' a : ℤ, rInt (N := N) (B := B) P ((H).toNNReal) (Fpos ((H).toNNReal) l bp a) a true) := by
      rw [hRpos_true_bal]
      exact le_add_left le_rfl
    intro htop
    apply hRpos_ne true
    have h1 : (⊤ : ℝ≥0∞) ≤ (∑' a : ℤ, rInt (N := N) (B := B) P ((H).toNNReal) (Fpos ((H).toNNReal) l bp a) a true) := by
      rw [← htop]
      exact hle
    exact le_antisymm le_top h1
  have hDTscaled_ne : ENNReal.ofReal (α : ℝ) * Dtot P N B (H) l bp ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDTne
  have hPT_int : (∫⁻ ω, jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp ∂P) =
      (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp ∂P) +
        ENNReal.ofReal (α : ℝ) * Dtot P N B (H) l bp := by
    rw [← hLPeq, ← hLNeq]
    exact hLPbal
  have hJT1_aem : AEMeasurable (fun ω => jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp) P := by
    have hm : AEMeasurable (fun ω => (∑ m : Bool, ∑' a : ℤ,
        lSum N B ((H).toNNReal) (Fpos ((H).toNNReal) l bp a) a m ω)) P := by
      apply aemeasurable_finsetSum_gen Finset.univ
      intro m _
      exact AEMeasurable.tsum (fun a => lSum_aemeasurable hMC ((H).toNNReal) (Fpos_meas ((H).toNNReal) l bp a) a m)
    apply hm.congr
    have hall : ∀ᵐ ω ∂P, ∀ a : ℤ, ∀ m : Bool,
        lSum N B ((H).toNNReal) (Fpos ((H).toNNReal) l bp a) a m ω =
          ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) ((H).toNNReal)),
            ENNReal.ofReal (ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) ((H).toNNReal) k) ((H).toNNReal) l bp a) :=
      ae_all_iff.mpr (fun a : ℤ => ae_all_iff.mpr (fun m : Bool => lSum_fpos_ae hg _ l bp a m))
    filter_upwards [hall] with ω hK
    simp_rw [hK]
    simp only [jumpTotal, one_mul]
    exact (tsum_bool_comm (fun m a =>
      ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) ((H).toNNReal)),
        ENNReal.ofReal (ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) ((H).toNNReal) k) ((H).toNNReal) l bp a))).symm
  have hJTm_aem : AEMeasurable (fun ω => jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp) P := by
    have hm : AEMeasurable (fun ω => (∑ m : Bool, ∑' a : ℤ,
        lSum N B ((H).toNNReal) (Fneg ((H).toNNReal) l bp a) a m ω)) P := by
      apply aemeasurable_finsetSum_gen Finset.univ
      intro m _
      exact AEMeasurable.tsum (fun a => lSum_aemeasurable hMC ((H).toNNReal) (Fneg_meas ((H).toNNReal) l bp a) a m)
    apply hm.congr
    have hall : ∀ᵐ ω ∂P, ∀ a : ℤ, ∀ m : Bool,
        lSum N B ((H).toNNReal) (Fneg ((H).toNNReal) l bp a) a m ω =
          ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) ((H).toNNReal)),
            ENNReal.ofReal (-ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) ((H).toNNReal) k) ((H).toNNReal) l bp a) :=
      ae_all_iff.mpr (fun a : ℤ => ae_all_iff.mpr (fun m : Bool => lSum_fneg_ae hg _ l bp a m))
    filter_upwards [hall] with ω hK
    simp_rw [hK]
    simp only [jumpTotal, neg_one_mul]
    exact (tsum_bool_comm (fun m a =>
      ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (a, m) ((H).toNNReal)),
        ENNReal.ofReal (-ringJump (N ω) (B ω) (point (fieldOf (N ω) (B ω)) (a, m) ((H).toNNReal) k) ((H).toNNReal) l bp a))).symm
  have hI1 : (∫⁻ ω, ENNReal.ofReal ((jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp).toReal) ∂P) =
      ∫⁻ ω, jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hg_full] with ω hω
    exact ENNReal.ofReal_toReal (gBase_change_totals (b := B ω) (bp := bp) (l := l) hω.1 hω.2 hbp).1
  have hIm : (∫⁻ ω, ENNReal.ofReal ((jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp).toReal) ∂P) =
      ∫⁻ ω, jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hg_full] with ω hω
    exact ENNReal.ofReal_toReal (gBase_change_totals (b := B ω) (bp := bp) (l := l) hω.1 hω.2 hbp).2.1
  have hf1_int : Integrable (fun ω => (jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp).toReal) P := by
    refine ⟨ENNReal.measurable_toReal.comp_aemeasurable hJT1_aem |>.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg))).mpr
    rw [hI1]
    exact lt_top_iff_ne_top.mpr hLPlint_ne
  have hfm_int : Integrable (fun ω => (jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp).toReal) P := by
    refine ⟨ENNReal.measurable_toReal.comp_aemeasurable hJTm_aem |>.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg))).mpr
    rw [hIm]
    exact lt_top_iff_ne_top.mpr hLNlint_ne
  have hmean2 : meanChangeP P N B (H) l bp =
      (∫⁻ ω, jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp ∂P).toReal -
        (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp ∂P).toReal := by
    unfold meanChangeP
    calc (∫ ω, (gBase (N ω) (B ω) (H).toNNReal (H).toNNReal l bp -
          gBase (N ω) (B ω) 0 (H).toNNReal l bp) ∂P)
        = ∫ ω, ((jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp).toReal -
            (jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp).toReal) ∂P := by
          apply integral_congr_ae
          filter_upwards [hg_full] with ω hω
          exact (gBase_change_totals (b := B ω) (bp := bp) (l := l) hω.1 hω.2 hbp).2.2
      _ = _ := by
        rw [integral_sub hf1_int hfm_int,
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg)) hf1_int.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => ENNReal.toReal_nonneg)) hfm_int.aestronglyMeasurable,
          hI1, hIm]
  have hLT_real : (∫⁻ ω, jumpTotal 1 (N ω) (B ω) ((H).toNNReal) l bp ∂P).toReal =
      (∫⁻ ω, jumpTotal (-1) (N ω) (B ω) ((H).toNNReal) l bp ∂P).toReal +
        (α : ℝ) * (Dtot P N B (H) l bp).toReal := by
    have h := congrArg ENNReal.toReal hPT_int
    rw [ENNReal.toReal_add hLNlint_ne hDTscaled_ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal α.property.1] at h
    exact h
  have hmc_final : meanChangeP P N B (H) l bp =
      (α : ℝ) * (Dtot P N B (H) l bp).toReal := by
    rw [hmean2, hLT_real]
    ring
  constructor
  · rw [hmc_final]
    exact mul_nonneg hα.le ENNReal.toReal_nonneg
  · rw [hmc_final]
    have hof : ENNReal.ofReal (α : ℝ) * Dtot P N B (H) l bp =
        ENNReal.ofReal ((α : ℝ) * (Dtot P N B (H) l bp).toReal) := by
      rw [ENNReal.ofReal_mul α.property.1, ENNReal.ofReal_toReal hDTne]
    have hLHS : ENNReal.ofReal (α : ℝ) * (∫⁻ r in Ioo (0:ℝ) (H),
        ∫⁻ ω, (∑' z : ℤ, lengthDensP N B (H) l bp r z ω) ∂P) =
        ENNReal.ofReal (α : ℝ) * Dtot P N B (H) l bp := by
      rfl
    exact hLHS.trans hof


lemma cutIdentityP_at (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hα : 0 < (α : ℝ)) (H : ℝ) (hH0 : 0 ≤ H) (l : Ordered.Offers) (hlj : ∀ k : Fin l.size, l.site k < l.j) :
    CutIdentityP P N B good (α : ℝ) H l := by
  filter_upwards [lengthIdentity_at hMC hGP hα H hH0 l hlj] with bp hbp
  exact ⟨hbp.1, (total_by_lengthP hMC hGP hH0 l bp).trans hbp.2⟩

lemma price_identity_of_cutP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (n : ℕ) {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ)
    {j : ℤ} (hj : ∀ i ∈ A, i < j) (hhor0 : 0 ≤ horFn n)
    (hcut : CutIdentityP P N B good (α : ℝ) (horFn n) (Gaussian.FlatSide.experiment A hA f j)) :
    ∫ o, ∫ ω, ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n
        (Gaussian.FlatSide.experiment A hA f j)).price o ω ∂P ∂cuts (α : ℝ) (horFn n) =
      (1/2 : ℝ) * (
        (∫ ω, (Gaussian.offered A hA f (fun i => lineScore (N ω) (marks (B ω)) i
            (initialWindow (horFn n).toNNReal) .output 0) - lineScore (N ω) (marks (B ω)) (j+1)
            (initialWindow (horFn n).toNNReal) .output 0) ^ 2 ∂P) -
        (∫ ω, (Gaussian.offered A hA f (fun i => lineScore (N ω) (marks (B ω)) i
            (initialWindow (horFn n).toNNReal) .output 0) - lineScore (N ω) (marks (B ω)) j
            (initialWindow (horFn n).toNNReal) .output 0) ^ 2 ∂P)) := by
  have htot := gBase_total hMC (horFn n).toNNReal hA f hj hcut
  rw [price_integralP (W := W) (slackCap := slackCap) (siteCap := siteCap) (cell := cell) (horFn := horFn) hMC hGP n _ hhor0
    (by rw [htot.2]; exact ENNReal.ofReal_ne_top), htot.2, ENNReal.toReal_ofReal htot.1]

end D1

end PriceIdentity

end TetrominoDeposition.Exchange
