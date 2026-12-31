/- Le Chen. The price identity and the meeting identity of the upright bar, from the statements of
the other units. Nothing here is unconditional: each hypothesis is a statement proved in its own
file. Book, Chapter 20 for the price, for the meeting. -/
module

public import TetrominoDeposition.Bar.JumpTarget
public import TetrominoDeposition.Bar.PriceIdentityTarget
public import TetrominoDeposition.Bar.InsertTarget
public import TetrominoDeposition.Bar.WinnerTarget
public import TetrominoDeposition.Exchange.PriceIdentity.CutByLength
public import TetrominoDeposition.Exchange.PriceTable.InsertGood

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Ages.Insert (addRing)

universe u

section Price

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}

/-- The integral of the prices over the cuts, as the integral of the density over the prices. -/
lemma price_integral (hP : FamilyPrice.{u}) (hD : BarDensMeas.{u}) (hE : PriceIsDens.{u})
    (hN : Clocks P N) (hG : Exchange.GoodSet P N (fun _ _ => true) ζ good) (n : ℕ)
    (l : Ordered.Offers)
    (hfin : ∫⁻ bp, ∫⁻ o, ∫⁻ ω, barDens N good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp) ∂P
      ∂Exchange.cuts 1 ((n : ℝ) ^ (1 + ζ)) ≠ ⊤) :
    ∫ o, ∫ ω, ((barFamily N W ζ g good).sample n l).price o ω ∂P
        ∂Exchange.cuts 1 ((n : ℝ) ^ (1 + ζ)) =
      (∫⁻ bp, ∫⁻ o, ∫⁻ ω, barDens N good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp) ∂P
        ∂Exchange.cuts 1 ((n : ℝ) ^ (1 + ζ))).toReal := by
  have hd : Measurable (barDens N good ((n : ℝ) ^ (1 + ζ)) l) := hD Ω N good hN.1 hG.1 hG.2.2.1 _ l
  obtain ⟨hp, -, h0, -⟩ := hP Ω P N W ζ g good hN hG n l
  let L : Exchange.Cut → ℝ≥0∞ := fun o =>
    ∫⁻ ω, ENNReal.ofReal (((barFamily N W ζ g good).sample n l).price o ω) ∂P
  have hL : Measurable L := (ENNReal.measurable_ofReal.comp hp).lintegral_prod_right'
  have hin (o : Exchange.Cut) :
      ∫ ω, ((barFamily N W ζ g good).sample n l).price o ω ∂P = (L o).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => h0 o ω)
      (hp.comp measurable_prodMk_left).aestronglyMeasurable
  have hswap : ∫⁻ o, L o ∂Exchange.cuts 1 ((n : ℝ) ^ (1 + ζ)) =
      ∫⁻ bp, ∫⁻ o, ∫⁻ ω, barDens N good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp) ∂P
        ∂Exchange.cuts 1 ((n : ℝ) ^ (1 + ζ)) := by
    have h1 : ∫⁻ o, L o ∂Exchange.cuts 1 ((n : ℝ) ^ (1 + ζ)) =
        ∫⁻ x, (∫⁻ bp : ℝ, barDens N good ((n : ℝ) ^ (1 + ζ)) l (x, bp))
          ∂((Exchange.cuts 1 ((n : ℝ) ^ (1 + ζ))).prod P) := by
      rw [lintegral_prod _ hd.lintegral_prod_right'.aemeasurable]
      exact lintegral_congr fun o => lintegral_congr fun ω => hE Ω P N W ζ g good hN hG n l o ω
    rw [h1, lintegral_lintegral_swap (f := fun x bp =>
      barDens N good ((n : ℝ) ^ (1 + ζ)) l (x, bp)) hd.aemeasurable]
    exact lintegral_congr fun bp => lintegral_prod _ (hd.comp measurable_prodMk_right).aemeasurable
  simp only [hin]
  rw [integral_toReal hL.aemeasurable (ae_lt_top hL (hswap ▸ hfin)), hswap]

end Price

/-- The price identity from units 3, 7, 11 and 13. -/
theorem barPriceIdentity_of (hP : FamilyPrice.{u}) (hD : BarDensMeas.{u}) (hE : PriceIsDens.{u})
    (hR : BarScoreRead) (hM : BaseMass.{u}) (hC : BarCutIdentity.{u}) :
    BarPriceIdentity.{u} := by
  intro Ω _ P _ N W ζ g good hN hG F
  filter_upwards [eventually_gt_atTop 0] with n hn A hA f j hAs hmax hj _ _
  have hlt : ∀ i ∈ A, i < j := fun i hi => lt_of_le_of_lt (Finset.mem_Icc.1 (hAs hi)).2 hj
  have hsites : ∀ k : Fin (Gaussian.FlatSide.experiment A hA f j).size,
      (Gaussian.FlatSide.experiment A hA f j).site k <
        (Gaussian.FlatSide.experiment A hA f j).j :=
    fun k => hlt _ (A.orderIsoOfFin rfl k).2
  have htot := hM Ω P N hN ((n : ℝ) ^ (1 + ζ)).toNNReal A hA f j hlt _
    (hC Ω P N ζ good hN hG n hn _ hsites)
  have hsq (c : ℤ) : ∫ ω, barSquare A hA f ((n : ℝ) ^ (1 + ζ)).toNNReal c (N ω) ∂P =
      ∫ ω, (Gaussian.offered A hA f (fun i => scoreFromZero N (fun _ => edgeMarks) .output 0 i
          ((n : ℝ) ^ (1+ζ)).toNNReal ω) -
        scoreFromZero N (fun _ => edgeMarks) .output 0 c ((n : ℝ) ^ (1+ζ)).toNNReal ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [search_event hN] with ω hω
    have h (i : ℤ) : barScore (N ω) ((n : ℝ) ^ (1+ζ)).toNNReal i =
        scoreFromZero N (fun _ => edgeMarks) .output 0 i ((n : ℝ) ^ (1+ζ)).toNNReal ω :=
      (hR.2 (N ω) hω.1 hω.2 _ i).1
    simp only [barSquare, funext h, h c]
  intro S L
  refine (price_integral (W := W) (g := g) hP hD hE hN hG n _
    (by rw [htot.2]; exact ENNReal.ofReal_ne_top)).trans ?_
  rw [htot.2, ENNReal.toReal_ofReal htot.1, hsq, hsq]

section Meeting

variable {n : Counts} {hor : Time} {l : Ordered.Offers}

/-- A meeting pair gives a meeting by the horizon. -/
lemma meetBy_of_pair {z : ℤ} {r : Time} (h0 : 0 < r) (hr : r ≤ hor)
    (h : WinMeetPair n edgeMarks hor l z r r) : MeetBy n edgeMarks hor hor l := by
  obtain ⟨-, -, e, he, h⟩ := h
  have h0' : (0 : ℝ) < r := h0
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt h0' (sub_lt_self (r : ℝ) he))
  have a := lt_of_le_of_lt (le_max_left _ _) h1
  exact ⟨q, a, h2.le.trans hr, h q (lt_of_le_of_lt (le_max_right _ _) h1) a h2⟩

/-- The rings of `a` at which the winners meet at `z` and `z + 1`. -/
def pairSum (n : Counts) (hor : Time) (l : Ordered.Offers) (z a : ℤ) : ℝ≥0∞ :=
  ∑' v : {v : Time // v ≤ hor ∧ ring n a v},
    if WinMeetPair n edgeMarks hor l z v (v : Time) then 1 else 0

/-- Over all sites and all rings the meeting is counted once. -/
lemma pairSum_total (hF : FirstMeeting) (hn : good n) (hl : ∀ k : Fin l.size, l.site k < l.j) :
    ∑' z : ℤ, (pairSum n hor l z z + pairSum n hor l z (z + 1)) =
      if MeetBy n edgeMarks hor hor l then 1 else 0 := by
  by_cases hm : MeetBy n edgeMarks hor hor l
  · obtain ⟨u, hu0, huh, hw, hring, huniq⟩ := hF n hn hor l hl hm
    set z := posA n edgeMarks hor l u with hz
    have hoff (a : ℤ) (ha : ¬ ring n a u) (z' : ℤ) : pairSum n hor l z' a = 0 := by
      refine tsum_eq_zero_iff.2 fun v => ite_eq_right fun h => ha ?_
      rw [← (huniq z' v v.2.2.1 v.2.1 h).1]
      exact v.2.2
    have hon (a : ℤ) (ha : ring n a u) : pairSum n hor l z a = 1 := by
      unfold pairSum
      rw [tsum_eq_single ⟨u, huh, ha⟩ fun v hv => ite_eq_right fun h =>
        hv (Subtype.ext (huniq z v v.2.2.1 v.2.1 h).1)]
      exact ite_eq_left hw
    have hzero (z' : ℤ) (h : z' ≠ z) (a : ℤ) : pairSum n hor l z' a = 0 :=
      tsum_eq_zero_iff.2 fun v => ite_eq_right fun h' =>
        h (huniq z' v v.2.2.1 v.2.1 h').2
    rw [tsum_eq_single z fun z' h => by rw [hzero z' h, hzero z' h, add_zero], ite_eq_left hm]
    rcases hring with h | h
    · rw [hon _ h, hoff _ (Exchange.PriceIdentity.not_ring_of_ne hn.1 h (by omega)), add_zero]
    · rw [hon _ h, hoff _ (Exchange.PriceIdentity.not_ring_of_ne hn.1 h (by omega)), zero_add]
  · have h0 (z a : ℤ) : pairSum n hor l z a = 0 :=
      tsum_eq_zero_iff.2 fun v => ite_eq_right fun h =>
        hm (meetBy_of_pair v.2.2.1 v.2.1 h)
    simp only [h0, add_zero, tsum_zero, hm, ite_false]

end Meeting

/-- The meeting identity from units 8, 9 and 12. -/
theorem barMeetingIdentity_of (hR : BarRegular.{u}) (hF : FirstMeeting) (hI : RingInsertion.{u})
    (hT : MeetTest) : BarMeetingIdentity.{u} := by
  intro Ω _ P _ N W ζ g good hN hG
  refine Eventually.of_forall fun n l hl => ?_
  have hsites : ∀ k : Fin l.size, l.site k < l.j := fun k => (hl.2 k).1
  have hreg := hR Ω P N W ζ g good hN hG n l
  set s := (barFamily N W ζ g good).sample n l with hs
  set H : ℝ := (n : ℝ) ^ (1 + ζ) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg n) _
  set hor : Time := H.toNNReal with hhor
  have hc : (hor : ℝ) = H := Real.coe_toNNReal H hH0
  choose E hEm hE using hT hor l
  let F : ℤ → Counts × Time → ℝ≥0∞ := fun z => (E z).indicator 1
  have hFm (z : ℤ) : Measurable (F z) := measurable_one.indicator (hEm z)
  have hFv {m : Counts} (hm : Graphical.good m) (z : ℤ) {r : Time} (h0 : 0 < r) (hr : r ≤ hor) :
      F z (m, r) = if WinMeetPair m edgeMarks hor l z r r then 1 else 0 := by
    simp only [F, indicator_apply, hE z m hm r h0 hr, Pi.one_apply]
  have hmeas : Measurable fun p : Exchange.Cut × Ω => ENNReal.ofReal (s.meeting p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hreg.meeting
  -- the two insertions at one length and one site
  have hval (z : ℤ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) H) :
      ∫⁻ ω, ENNReal.ofReal (s.meeting (H - r, z) ω) ∂P =
        ∫⁻ ω, F z (addRing z r.toNNReal (N ω), r.toNNReal) ∂P +
        ∫⁻ ω, F z (addRing (z+1) r.toNNReal (N ω), r.toNNReal) ∂P := by
    have hr0 : 0 < r.toNNReal := Real.toNNReal_pos.2 hr.1
    have hrh : r.toNNReal ≤ hor := Real.toNNReal_le_toNNReal hr.2.le
    have hadd (a : ℤ) : Measurable fun ω => (addRing a r.toNNReal (N ω), r.toNNReal) :=
      (((hI Ω P N hN a hor).1.comp (measurable_const.prodMk hN.1))).prodMk measurable_const
    have h1 : Measurable fun ω => F z (addRing z r.toNNReal (N ω), r.toNNReal) :=
      (hFm z).comp (hadd z)
    rw [← lintegral_add_left h1]
    refine lintegral_congr_ae ?_
    filter_upwards [hG.2.1, ae_all_iff.2 fun a => quiet_at hN a r.toNNReal] with ω hω hq
    have hg := hG.2.2.1 ω hω
    have hga (a : ℤ) := Exchange.PriceTable.InsertChain.good_addRing (z := a) hg hr0 hq
    have hcut : H - (H - r) = r := by ring
    have hm : s.meeting (H - r, z) ω = meetCount (N ω) hor H l (H - r, z) := ite_eq_left hω
    rw [hm, hFv (hga z) z hr0 hrh, hFv (hga (z+1)) z hr0 hrh]
    simp only [meetCount, insEvent, hcut, Real.coe_toNNReal r hr.1.le]
    rw [ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    congr 1 <;> split_ifs <;> simp
  have hins (z a : ℤ) : ∫⁻ r in Ioo (0 : ℝ) H,
      ∫⁻ ω, F z (addRing a r.toNNReal (N ω), r.toNNReal) ∂P =
      ∫⁻ ω, pairSum (N ω) hor l z a ∂P ∧
      AEMeasurable (fun ω => pairSum (N ω) hor l z a) P := by
    obtain ⟨h1, h2⟩ := (hI Ω P N hN a hor).2 (F z) (hFm z)
    have he : (fun ω => ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v}, F z (N ω, v)) =ᵐ[P]
        fun ω => pairSum (N ω) hor l z a := by
      filter_upwards [hG.2.1] with ω hω
      exact tsum_congr fun v => hFv (hG.2.2.1 ω hω) z v.2.2.1 v.2.1
    rw [← hc, ← h2]
    exact ⟨lintegral_congr_ae he, h1.congr he⟩
  have hmr (z a : ℤ) : Measurable fun r : ℝ =>
      ∫⁻ ω, F z (addRing a r.toNNReal (N ω), r.toNNReal) ∂P := by
    have h : Measurable fun p : ℝ × Ω => F z (addRing a p.1.toNNReal (N p.2), p.1.toNNReal) :=
      (hFm z).comp (((hI Ω P N hN a hor).1.comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk (hN.1.comp measurable_snd))).prodMk
          (measurable_real_toNNReal.comp measurable_fst))
    exact h.lintegral_prod_right'
  have hm2 (z : ℤ) : Measurable fun r : ℝ =>
      ∫⁻ ω, F z (addRing z r.toNNReal (N ω), r.toNNReal) ∂P +
        ∫⁻ ω, F z (addRing (z+1) r.toNNReal (N ω), r.toNNReal) ∂P := (hmr z z).add (hmr z (z+1))
  have hp2 (z : ℤ) : AEMeasurable (fun ω =>
      pairSum (N ω) hor l z z + pairSum (N ω) hor l z (z+1)) P := (hins z z).2.add (hins z (z+1)).2
  have hG1 : Measurable fun o : Exchange.Cut => ∫⁻ ω, ENNReal.ofReal (s.meeting o ω) ∂P :=
    hmeas.lintegral_prod_right'
  change ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂Exchange.cuts 1 H ∂P = P s.meets
  rw [lintegral_lintegral_swap
    (f := fun ω o => ENNReal.ofReal (s.meeting o ω)) (hmeas.comp measurable_swap).aemeasurable]
  unfold Exchange.cuts
  rw [lintegral_prod _ hG1.aemeasurable]
  simp only [ENNReal.ofReal_one, one_smul, lintegral_count]
  rw [Exchange.PriceIdentity.lintegral_reflect H fun t =>
    ∑' z : ℤ, ∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P]
  rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr => tsum_congr fun z => hval z r hr,
    lintegral_tsum fun z => (hm2 z).aemeasurable]
  have hz (z : ℤ) : ∫⁻ r in Ioo (0 : ℝ) H,
      (∫⁻ ω, F z (addRing z r.toNNReal (N ω), r.toNNReal) ∂P +
        ∫⁻ ω, F z (addRing (z+1) r.toNNReal (N ω), r.toNNReal) ∂P) =
      ∫⁻ ω, (pairSum (N ω) hor l z z + pairSum (N ω) hor l z (z+1)) ∂P := by
    rw [lintegral_add_left (hmr z z), (hins z z).1, (hins z (z+1)).1,
      lintegral_add_left' (hins z z).2]
  rw [tsum_congr hz, ← lintegral_tsum hp2,
    ← lintegral_indicator_one hreg.meets]
  refine lintegral_congr_ae ?_
  filter_upwards [hG.2.1] with ω hω
  rw [pairSum_total hF (hG.2.2.1 ω hω) hsites, hc]
  have hme : ω ∈ s.meets ↔ MeetBy (N ω) edgeMarks hor H l := ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩
  simp only [indicator_apply, hme, Pi.one_apply]

end TetrominoDeposition.Bar
