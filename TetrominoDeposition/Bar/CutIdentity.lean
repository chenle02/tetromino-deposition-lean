/-
Le Chen. The mean change of the base total of the upright bar over the horizon is the integral
of the density of the price over the cuts. The change is the sum of the jumps at the rings; in
the mean each ring is one added launch; summed over the sites the added launches give the
density. Edge-first contact, as in T:sh-order. Book, Chapter 20. The premises are the
statements of units 7, 8, 9 and 11, by name.
-/
module

public import TetrominoDeposition.Bar.JumpSteps
public import TetrominoDeposition.Bar.JumpMean
public import TetrominoDeposition.Bar.JumpTest
public import TetrominoDeposition.Bar.Meeting
public import TetrominoDeposition.Bar.PriceIntTarget
public import TetrominoDeposition.Exchange.PriceIdentity.CutByLength

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Ages.Insert (addRing)
open Exchange.PriceIdentity (tiePrices tiePrices_ae)

universe u

/-! ### Positive and negative parts of a finite sum -/

section Parts

variable {ι κ : Type*} (s : Finset ι)

lemma ofReal_max (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

lemma sum_ofReal (f : ι → ℝ) :
    ∑ i ∈ s, ENNReal.ofReal (f i) = ENNReal.ofReal (∑ i ∈ s, max (f i) 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => le_max_right _ _]
  exact Finset.sum_congr rfl fun i _ => (ofReal_max _).symm

lemma sum_parts (f : ι → ℝ) :
    ∑ i ∈ s, f i = ∑ i ∈ s, max (f i) 0 - ∑ i ∈ s, max (-f i) 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (f i) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

lemma sum_toReal (f : ι → ℝ) : ∑ i ∈ s, f i =
    (∑ i ∈ s, ENNReal.ofReal (f i)).toReal - (∑ i ∈ s, ENNReal.ofReal (-f i)).toReal := by
  rw [sum_ofReal, sum_ofReal, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal, ← sum_parts]
  all_goals exact Finset.sum_nonneg fun i _ => le_max_right _ _

lemma sum_balance {f g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∑ i ∈ s, ENNReal.ofReal (f i) =
      ∑ i ∈ s, ENNReal.ofReal (-f i) + ∑ i ∈ s, ENNReal.ofReal (g i) := by
  rw [sum_ofReal, sum_ofReal, ← ENNReal.ofReal_sum_of_nonneg hg, ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun i _ => le_max_right _ _) (Finset.sum_nonneg hg), ← h]
  congr 1
  linarith [sum_parts s f]

end Parts

/-- A sum over the rings of all sites is a sum over the finite set that carries it. -/
lemma sum_all_rings {n : Counts} {hor : Time} {R : Finset (ℤ × Time)}
    (hR : ∀ p ∈ R, p.2 ≤ hor ∧ ring n p.1 p.2) (g : ℤ × Time → ℝ≥0∞)
    (h0 : ∀ (a : ℤ) (v : Time), v ≤ hor → ring n a v → (a, v) ∉ R → g (a, v) = 0) :
    ∑' a : ℤ, ∑' v : {v : Time // v ≤ hor ∧ ring n a v}, g (a, v) = ∑ p ∈ R, g p := by
  have h1 (a : ℤ) : ∑' v : {v : Time // v ≤ hor ∧ ring n a v}, g (a, v) =
      ∑' v : Time, if v ≤ hor ∧ ring n a v then g (a, v) else 0 := by
    refine (tsum_subtype {v : Time | v ≤ hor ∧ ring n a v} fun v => g (a, v)).trans ?_
    exact tsum_congr fun v => by simp only [indicator_apply, mem_ofPred_eq]
  simp only [h1]
  rw [← tsum_prod (f := fun a v => if v ≤ hor ∧ ring n a v then g (a, v) else 0),
    tsum_eq_sum (s := R) fun p hp => ?_]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (hR p hp)
  · split_ifs with h
    · exact h0 _ _ h.1 h.2 hp
    · rfl

section Sites

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {hor : Time} {F : ℤ → Counts × Time → ℝ≥0∞}

/-- The ring insertion summed over the sites. -/
lemma insertion_sites (hN : Clocks P N) (hF : ∀ a, Measurable (F a)) :
    AEMeasurable (fun ω => ∑' a : ℤ, ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v},
      F a (N ω, v)) P ∧
    ∫⁻ ω, (∑' a : ℤ, ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v}, F a (N ω, v)) ∂P =
      ∫⁻ t in Ioo (0 : ℝ) (hor : ℝ),
        ∫⁻ ω, (∑' a : ℤ, F a (addRing a t.toNNReal (N ω), t.toNNReal)) ∂P := by
  have h (a : ℤ) := (ringInsertion Ω P N hN a hor).2 (F a) (hF a)
  have hj (a : ℤ) : Measurable fun p : ℝ × Ω =>
      F a (addRing a p.1.toNNReal (N p.2), p.1.toNNReal) :=
    (hF a).comp (((addRing_meas a).comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      (hN.1.comp measurable_snd))).prodMk (measurable_real_toNNReal.comp measurable_fst))
  refine ⟨AEMeasurable.tsum fun a => (h a).1, ?_⟩
  rw [lintegral_tsum fun a => (h a).1, tsum_congr fun a => (h a).2,
    ← lintegral_tsum fun a => (hj a).lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun t =>
    (lintegral_tsum fun a => ((hj a).comp measurable_prodMk_left).aemeasurable).symm

end Sites

/-- The cut identity from the four statements of the other units. -/
theorem barCutIdentity_of (hD : BarDensMeas.{u}) (hI : InsertAvoid) (hE : PassageExchange)
    (hB : BaseSteady) : BarCutIdentity.{u} := by
  intro Ω _ P _ N ζ good hN hG n _ l hl
  dsimp only
  set H : ℝ := (n : ℝ) ^ (1 + ζ) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set hor : Time := H.toNNReal with hhor
  have hc : (hor : ℝ) = H := Real.coe_toNNReal H hH0
  have hgood : ∀ᵐ ω ∂P, Graphical.good (N ω) := hG.2.1.mono fun ω hω => hG.2.2.1 ω hω
  obtain ⟨C, hC, hmean⟩ := jumpMean Ω P N hN hor l
  filter_upwards [tiePrices_ae l] with bp hbp
  choose D hDm hDv using jumpTest hor l bp
  let Fp : ℤ → Counts × Time → ℝ≥0∞ := fun a p => ENNReal.ofReal (D a p)
  let Fn : ℤ → Counts × Time → ℝ≥0∞ := fun a p => ENNReal.ofReal (-D a p)
  let Sp : Ω → ℝ≥0∞ := fun ω =>
    ∑' a : ℤ, ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v}, Fp a (N ω, v)
  let Sn : Ω → ℝ≥0∞ := fun ω =>
    ∑' a : ℤ, ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v}, Fn a (N ω, v)
  obtain ⟨hpm, hpi⟩ := insertion_sites (hor := hor) (F := Fp) hN
    fun a => ENNReal.measurable_ofReal.comp (hDm a)
  obtain ⟨hnm, hni⟩ := insertion_sites (hor := hor) (F := Fn) hN
    fun a => ENNReal.measurable_ofReal.comp (hDm a).neg
  change AEMeasurable Sp P at hpm
  change AEMeasurable Sn P at hnm
  change ∫⁻ ω, Sp ω ∂P = _ at hpi
  change ∫⁻ ω, Sn ω ∂P = _ at hni
  let dens : ℝ → ℤ → Ω → ℝ≥0∞ := fun r z ω => barDens N good H l (((H - r, z), ω), bp)
  have hjoint : Measurable (barDens N good H l) := hD Ω N good hN.1 hG.1 hG.2.2.1 H l
  have hdm (z : ℤ) : Measurable fun p : ℝ × Ω => dens p.1 z p.2 :=
    hjoint.comp ((((measurable_const.sub measurable_fst).prodMk measurable_const).prodMk
      measurable_snd).prodMk measurable_const)
  have hdm2 : Measurable fun r : ℝ => ∫⁻ ω, (∑' z : ℤ, dens r z ω) ∂P :=
    (Measurable.tsum hdm).lintegral_prod_right'
  -- the added launches at one time
  have hins (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) H) : ∀ᵐ ω ∂P, Graphical.good (N ω) ∧ ω ∈ good ∧
      ∀ a : ℤ, D a (addRing a r.toNNReal (N ω), r.toNNReal) =
        jumpAt (N ω) r.toNNReal hor l bp a := by
    have hr0 : 0 < r.toNNReal := Real.toNNReal_pos.2 hr.1
    have hrh : r.toNNReal ≤ hor := Real.toNNReal_le_toNNReal hr.2.le
    filter_upwards [hG.2.1, ae_all_iff.2 fun a => quiet_at hN a r.toNNReal] with ω hω hq
    have hg := hG.2.2.1 ω hω
    refine ⟨hg, hω, fun a => ?_⟩
    rw [hDv a _ (Exchange.PriceTable.InsertChain.good_addRing hg hr0 hq) _ hr0 hrh]
    exact jumpInsert_of hI _ hg _ _ hr0 hrh hq l bp a
  have hbal (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) H) :
      ∫⁻ ω, (∑' a : ℤ, Fp a (addRing a r.toNNReal (N ω), r.toNNReal)) ∂P =
        ∫⁻ ω, (∑' a : ℤ, Fn a (addRing a r.toNNReal (N ω), r.toNNReal)) ∂P +
          ∫⁻ ω, (∑' z : ℤ, dens r z ω) ∂P := by
    have hds : Measurable fun ω => ∑' z : ℤ, dens r z ω :=
      Measurable.tsum fun z => (hdm z).comp measurable_prodMk_left
    rw [← lintegral_add_right _ hds]
    refine lintegral_congr_ae ?_
    filter_upwards [hins r hr] with ω ⟨hg, hω, hj⟩
    have hrh : r.toNNReal ≤ hor := Real.toNNReal_le_toNNReal hr.2.le
    obtain ⟨S, hoff, hset, hsum⟩ := jumpSum_of_exchange hE _ hg _ _ hrh l hl bp hbp
    have hz (a : ℤ) (ha : a ∉ S) : jumpAt (N ω) r.toNNReal hor l bp a = 0 := by
      unfold jumpAt
      dsimp only
      rw [(hoff a ha).1, (hoff a ha).2, sub_self]
    have hcut : H - (H - r) = r := by ring
    let q : ℤ → ℝ := fun z => if bp ∈ priceSet move (N ω) edgeMarks r.toNNReal hor l (H - r, z)
      then priceInt stay move (N ω) edgeMarks r.toNNReal hor l (H - r, z) bp else 0
    have hq0 (z : ℤ) : 0 ≤ q z := by
      dsimp only [q]
      split_ifs
      · unfold priceInt
        exact add_nonneg (le_max_right _ _) (le_max_right _ _)
      · exact le_rfl
    have hdq (z : ℤ) : dens r z ω = ENNReal.ofReal (q z) := by
      dsimp only [dens, q, barDens]
      rw [hcut]
      by_cases h : bp ∈ priceSet move (N ω) edgeMarks r.toNNReal hor l (H - r, z)
      · rw [ite_eq_left ⟨hω, h⟩, ite_eq_left h]
      · rw [ite_eq_right fun h' => h h'.2, ite_eq_right h, ENNReal.ofReal_zero]
    dsimp only [Fp, Fn]
    simp only [hj, hdq]
    rw [tsum_eq_sum (s := S) fun a ha => by rw [hz a ha, ENNReal.ofReal_zero],
      tsum_eq_sum (s := S) fun a ha => by rw [hz a ha, neg_zero, ENNReal.ofReal_zero],
      tsum_eq_sum (s := S) fun z hz' => by
        dsimp only [q]
        rw [ite_eq_right (hset _ z hz'), ENNReal.ofReal_zero]]
    exact sum_balance S (fun z _ => hq0 z) (hsum (H - r))
  -- the two totals and the density
  set E : ℝ≥0∞ := ∫⁻ r in Ioo (0 : ℝ) H, ∫⁻ ω, (∑' z : ℤ, dens r z ω) ∂P with hEdef
  have htot : ∫⁻ ω, Sp ω ∂P = ∫⁻ ω, Sn ω ∂P + E := by
    rw [hpi, hni, hc, hEdef, ← lintegral_add_right _ hdm2]
    exact setLIntegral_congr_fun measurableSet_Ioo hbal
  have hfin : ∫⁻ ω, Sp ω ∂P ≠ ⊤ := by
    have hle : ∫⁻ ω, Sp ω ∂P ≤ ∫⁻ _ in Ioo (0 : ℝ) H, C := by
      rw [hpi, hc]
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      refine (lintegral_mono_ae ?_).trans
        (hmean bp r.toNNReal (Real.toNNReal_le_toNNReal hr.2.le))
      filter_upwards [hins r hr] with ω hω
      refine tsum_le_tsum fun a => ?_
      dsimp only [Fp]
      rw [hω.2.2 a]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    refine ne_top_of_le_ne_top ?_ hle
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  have hfinN : ∫⁻ ω, Sn ω ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (htot ▸ le_self_add)
  have hfinE : E ≠ ⊤ := ne_top_of_le_ne_top hfin (htot ▸ le_add_self)
  -- the change is the difference of the two totals
  have hpath : (fun ω => baseChange (N ω) hor l bp) =ᵐ[P]
      fun ω => (Sp ω).toReal - (Sn ω).toReal := by
    filter_upwards [hgood] with ω hω
    obtain ⟨R, hR, h0, hch⟩ := jumpTelescope_of hB _ hω hor l bp hbp
    have hval (a : ℤ) (v : {v : Time // v ≤ hor ∧ ring (N ω) a v}) :
        D a (N ω, v) = ringJump (N ω) v hor l bp a := hDv a _ hω _ v.2.2.1 v.2.1
    have e1 : Sp ω = ∑ p ∈ R, ENNReal.ofReal (ringJump (N ω) p.2 hor l bp p.1) := by
      dsimp only [Sp, Fp]
      simp only [hval]
      exact sum_all_rings hR (fun p => ENNReal.ofReal (ringJump (N ω) p.2 hor l bp p.1))
        fun a v h1 h2 h3 => by simp only [h0 a v h1 h2 h3, ENNReal.ofReal_zero]
    have e2 : Sn ω = ∑ p ∈ R, ENNReal.ofReal (-ringJump (N ω) p.2 hor l bp p.1) := by
      dsimp only [Sn, Fn]
      simp only [hval]
      exact sum_all_rings hR (fun p => ENNReal.ofReal (-ringJump (N ω) p.2 hor l bp p.1))
        fun a v h1 h2 h3 => by simp only [h0 a v h1 h2 h3, neg_zero, ENNReal.ofReal_zero]
    rw [e1, e2, hch]
    exact sum_toReal R _
  have hint : ∫ ω, baseChange (N ω) hor l bp ∂P = E.toReal := by
    rw [integral_congr_ae hpath, integral_sub (integrable_toReal_of_lintegral_ne_top hpm hfin)
      (integrable_toReal_of_lintegral_ne_top hnm hfinN),
      integral_toReal hpm (ae_lt_top' hpm hfin), integral_toReal hnm (ae_lt_top' hnm hfinN),
      htot, ENNReal.toReal_add hfinN hfinE]
    ring
  rw [hint]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal hfinE, hEdef]
  have hsec : Measurable fun o : Exchange.Cut => ∫⁻ ω, barDens N good H l ((o, ω), bp) ∂P :=
    (hjoint.comp measurable_prodMk_right).lintegral_prod_right'
  unfold Exchange.cuts
  rw [lintegral_prod _ hsec.aemeasurable]
  simp only [ENNReal.ofReal_one, one_smul, lintegral_count]
  rw [Exchange.PriceIdentity.lintegral_reflect H fun t =>
    ∑' z : ℤ, ∫⁻ ω, barDens N good H l (((t, z), ω), bp) ∂P]
  exact lintegral_congr fun r =>
    (lintegral_tsum fun z => ((hdm z).comp measurable_prodMk_left).aemeasurable).symm

end TetrominoDeposition.Bar
