/-
Le Chen. From the identity at one fixed price to the price integral: core (B) of X02
(E:tt-price) follows from `PriceCutIdentity`.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.EndLaw
public import TetrominoDeposition.Exchange.PriceIdentity.PriceLintegral
public import TetrominoDeposition.Exchange.PriceIdentity.SamplePriceFacts
public import TetrominoDeposition.Exchange.PriceTable.PriceField
public import TetrominoDeposition.Exchange.PriceCoresTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {good : Set Ω} {ζ g : ℝ} {W : ℕ → ℝ}

/-- The untruncated price density at a cut, a clock point and a price. -/
def priceDens (N : Ω → Counts) (B : Ω → Bits) (good : Set Ω) (H : ℝ) (l : Ordered.Offers)
    (q : (Cut × Ω) × ℝ) : ℝ≥0∞ :=
  if q.1.2 ∈ good ∧ q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal
      H.toNNReal l q.1.1 then
    ENNReal.ofReal (PriceSample.priceInt (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal
      H.toNNReal l q.1.1 q.2) else 0

/-- The mean change of the translated maximum when the cut runs over the horizon. -/
def meanChange (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (H : ℝ) (l : Ordered.Offers) (bp : ℝ) : ℝ :=
  ∫ ω, (gBase (N ω) (B ω) H.toNNReal H.toNNReal l bp - gBase (N ω) (B ω) 0 H.toNNReal l bp) ∂P

/-- The identity at one price: the total density over the cuts is the mean change. -/
def CutIdentity (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (good : Set Ω) (α H : ℝ)
    (l : Ordered.Offers) : Prop :=
  ∀ᵐ bp : ℝ, 0 ≤ meanChange P N B H l bp ∧
    ∫⁻ o, ∫⁻ ω, priceDens N B good H l ((o, ω), bp) ∂P ∂cuts α H =
      ENNReal.ofReal (meanChange P N B H l bp)

omit [IsProbabilityMeasure P] in
lemma priceDens_meas (hMC : MarkedClocks α P N B) (hG : GoodSet P N B ζ good) {H : ℝ} (hH : 0 ≤ H)
    (l : Ordered.Offers) : Measurable (priceDens N B good H l) := by
  have hproj : Measurable (fun q : (Cut × Ω) × ℝ => q.1.2) := by fun_prop
  have hN' : Measurable (fun q : (Cut × Ω) × ℝ => N q.1.2) := hMC.1.1.comp hproj
  have hB' : Measurable (fun q : (Cut × Ω) × ℝ => B q.1.2) := hMC.2.1.comp hproj
  have hS : MeasurableSet {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} := hG.1.preimage hproj
  have hg : ∀ q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good}, Graphical.good (N q.1.2) :=
    fun q hq => hG.2.2.1 q.1.2 hq
  have hr : Measurable (fun q : (Cut × Ω) × ℝ => H - q.1.1.1) := by fun_prop
  have hb : Measurable (fun q : (Cut × Ω) × ℝ => q.2) := by fun_prop
  have ho : Measurable (fun q : (Cut × Ω) × ℝ => q.1.1) := by fun_prop
  have hset := PriceTable.priceSet_measJ hN' hB' hr hb ho H (Real.coe_toNNReal H hH) hH l hS hg
  have hm := PriceTable.priceIntMod hN' hB' hr hb ho H.toNNReal H (Real.coe_toNNReal H hH) hH l hS hg
  have he : priceDens N B good H l =
      {q : (Cut × Ω) × ℝ | q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} ∧
        q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal H.toNNReal l q.1.1}.indicator
        (fun q => ENNReal.ofReal (hm.val q)) := by
    funext q
    by_cases hq : q.1.2 ∈ good ∧ q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2)
        (H - q.1.1.1).toNNReal H.toNNReal l q.1.1
    · rw [indicator_of_mem (show q ∈ {q : (Cut × Ω) × ℝ | q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} ∧
        q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal H.toNNReal l q.1.1} from hq)]
      rw [priceDens, ite_eq_left hq, ← hm.eq q hq.1]
    · rw [indicator_of_notMem (show q ∉ {q : (Cut × Ω) × ℝ | q ∈ {q : (Cut × Ω) × ℝ | q.1.2 ∈ good} ∧
        q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2) (H - q.1.1.1).toNNReal H.toNNReal l q.1.1} from hq)]
      rw [priceDens, ite_eq_right hq]
  rw [he]
  exact (ENNReal.measurable_ofReal.comp hm.meas).indicator hset

omit [IsProbabilityMeasure P] in
/-- The price of a cut is the integral of its density. -/
lemma ofReal_price (hG : GoodSet P N B ζ good) (n : ℕ) (l : Ordered.Offers) (o : Cut) (ω : Ω) :
    ENNReal.ofReal (((priceFamily N B (α : ℝ) W ζ g good).sample n l).price o ω) =
      ∫⁻ bp, priceDens N B good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp) := by
  have hH : (0:ℝ) ≤ (n : ℝ) ^ (1 + ζ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  by_cases hw : ω ∈ good
  · have hs := (PriceTable.price_section_meas (b := B ω) (l := l) (o := o) (hG.2.2.1 ω hw)
      ((n : ℝ) ^ (1 + ζ) - o.1) _ (Real.coe_toNNReal _ hH) hH).1
    rw [ofReal_sample_price hG n l o ω hw, ← lintegral_indicator hs]
    refine lintegral_congr fun bp => ?_
    simp only [priceDens, hw, true_and, indicator_apply]
  · have h0 : ((priceFamily N B (α : ℝ) W ζ g good).sample n l).price o ω = 0 := ite_eq_right hw
    simp [h0, priceDens, hw]

instance cuts_sFinite (a H : ℝ) : SFinite (cuts a H) := by
  unfold cuts
  infer_instance

/-- The table entry of the price, as the integral over the prices. -/
lemma price_integral (hMC : MarkedClocks α P N B) (hG : GoodSet P N B ζ good) (n : ℕ)
    (l : Ordered.Offers) (hfin : ∫⁻ bp, ∫⁻ o, ∫⁻ ω, priceDens N B good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp)
      ∂P ∂cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) ≠ ⊤) :
    ∫ o, ∫ ω, ((priceFamily N B (α : ℝ) W ζ g good).sample n l).price o ω ∂P
        ∂cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) =
      (∫⁻ bp, ∫⁻ o, ∫⁻ ω, priceDens N B good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp)
        ∂P ∂cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ))).toReal := by
  have hH : (0:ℝ) ≤ (n : ℝ) ^ (1 + ζ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hd := priceDens_meas hMC hG hH l
  have hp := PriceTable.price_meas_reg (W := W) (g := g) hMC hG n l
  let L : Cut → ℝ≥0∞ := fun o =>
    ∫⁻ ω, ENNReal.ofReal (((priceFamily N B (α : ℝ) W ζ g good).sample n l).price o ω) ∂P
  have hL : Measurable L := (ENNReal.measurable_ofReal.comp hp).lintegral_prod_right'
  have hin (o : Cut) : ∫ ω, ((priceFamily N B (α : ℝ) W ζ g good).sample n l).price o ω ∂P =
      (L o).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sample_price_nonneg hG n l o ω)
      (hp.comp measurable_prodMk_left).aestronglyMeasurable
  have hswap : ∫⁻ o, L o ∂cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) =
      ∫⁻ bp, ∫⁻ o, ∫⁻ ω, priceDens N B good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp)
        ∂P ∂cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) := by
    have h1 : ∫⁻ o, L o ∂cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) =
        ∫⁻ x, (∫⁻ bp : ℝ, priceDens N B good ((n : ℝ) ^ (1 + ζ)) l (x, bp))
          ∂((cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ))).prod P) := by
      rw [lintegral_prod _ hd.lintegral_prod_right'.aemeasurable]
      exact lintegral_congr fun o => lintegral_congr fun ω => ofReal_price hG n l o ω
    rw [h1, lintegral_lintegral_swap (f := fun x bp =>
      priceDens N B good ((n : ℝ) ^ (1 + ζ)) l (x, bp)) hd.aemeasurable]
    exact lintegral_congr fun bp => lintegral_prod _ (hd.comp measurable_prodMk_right).aemeasurable
  simp only [hin]
  rw [integral_toReal hL.aemeasurable (ae_lt_top hL (hswap ▸ hfin)), hswap]

/-- The price integral identity from the identity at almost every price. -/
theorem price_identity_of_cut (hMC : MarkedClocks α P N B) (hG : GoodSet P N B ζ good) (n : ℕ)
    {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) {j : ℤ} (hj : ∀ i ∈ A, i < j)
    (hcut : CutIdentity P N B good (α : ℝ) ((n : ℝ) ^ (1 + ζ)) (Gaussian.FlatSide.experiment A hA f j)) :
    ∫ o, ∫ ω, ((priceFamily N B (α : ℝ) W ζ g good).sample n
        (Gaussian.FlatSide.experiment A hA f j)).price o ω ∂P ∂cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) =
      (1/2 : ℝ) * (
        (∫ ω, (Gaussian.offered A hA f (fun i => lineScore (N ω) (marks (B ω)) i
            (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) - lineScore (N ω) (marks (B ω)) (j+1)
            (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P) -
        (∫ ω, (Gaussian.offered A hA f (fun i => lineScore (N ω) (marks (B ω)) i
            (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) - lineScore (N ω) (marks (B ω)) j
            (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P)) := by
  have htot := gBase_total hMC ((n : ℝ) ^ (1 + ζ)).toNNReal hA f hj hcut
  rw [price_integral hMC hG n _ (by rw [htot.2]; exact ENNReal.ofReal_ne_top), htot.2,
    ENNReal.toReal_ofReal htot.1]

end TetrominoDeposition.Exchange.PriceIdentity

namespace TetrominoDeposition.Exchange

open Graphical Cell
open PriceIdentity (CutIdentity)

/-- The identity at almost every fixed price, on every clock space, at every positive size
and every list whose sites lie to the left of j. Not proved in this file. -/
def PriceCutIdentity.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Graphical.Counts) (B : Ω → Bits) (ζ : ℝ) (good : Set Ω),
      MarkedClocks α P N B → GoodSet P N B ζ good →
      ∀ n : ℕ, 0 < n → ∀ l : Ordered.Offers, (∀ k : Fin l.size, l.site k < l.j) →
        CutIdentity P N B good (α : ℝ) ((n : ℝ) ^ (1 + ζ)) l

/-- Core (B) of X02 from the identity at a fixed price. -/
theorem priceGeneratorCore_of_cut.{u} (h : PriceCutIdentity.{u}) : PriceGeneratorCore.{u} := by
  intro α hα Ω _ P _ N B W ζ g good hMC hG
  filter_upwards [eventually_gt_atTop 0] with n hn A hA f j hsub _ hj _ _
  have hlt : ∀ i ∈ A, i < j := fun i hi => (Finset.mem_Icc.1 (hsub hi)).2.trans_lt hj
  exact PriceIdentity.price_identity_of_cut hMC hG n hA f hlt
    (h α hα Ω P N B ζ good hMC hG n hn _ fun k => hlt _ (A.orderIsoOfFin rfl k).2)

end TetrominoDeposition.Exchange
