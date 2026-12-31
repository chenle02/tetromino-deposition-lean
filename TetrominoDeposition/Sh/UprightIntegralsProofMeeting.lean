/-
Le Chen. T:sh-order, I12a. The two insertions at a fixed horizon. Adapted from
Bar.barMeetingIdentity_of in Bar.IdentityFromParts. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsProofPhysical

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Integrals

open Graphical (Time Counts Clocks)
open Bar

open Graphical Cell
open Ages.Insert (addRing)

universe u

/-- The insertion calculation is valid for every strictly ordered
list. The only size used here is the sample index 2. -/
theorem meet_total (hR : BarRegular.{u}) (hF : FirstMeeting) (hI : RingInsertion.{u})
    (hT : MeetTest) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {ζ : ℝ} {G : Set Ω} (hN : Clocks P N)
    (hG : Exchange.GoodSet P N (fun _ _ => true) ζ G)
    {l : Ordered.Offers} (hsites : ∀ k, l.site k < l.j) :
    let s := reader N ζ G l
    let H := ((2:ℕ) : ℝ) ^ (1+ζ)
    (∫⁻ o, ∫⁻ ω, ENNReal.ofReal (s.meeting o ω) ∂P ∂Exchange.cuts 1 H) = P s.meets := by
  intro s H
  have hreg : s.Regular := hR Ω P N (fun _ => 0) ζ 0 G hN hG 2 l
  have hH0 : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let hor : Time := H.toNNReal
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

theorem meeting : IntegratedMeeting.{u} := by
  intro Ω _ P _ N hn H hH l hl ν E
  obtain ⟨ζ,hζ⟩ := horizon hH
  obtain ⟨G,hG⟩ := exists_goodSet hn ζ
  let s := reader N ζ G (uprightOffers l)
  have hr := barRegular (cutScoresMeas scoresMeas) (familyPrice scoresMeas) familyMeas
  have hreg : s.Regular := hr Ω P N (fun _ => 0) ζ 0 G hn hG 2 (uprightOffers l)
  have he := meet_total hr (firstMeeting barParentSelection) ringInsertion meetTest hn hG
    (l := uprightOffers l) hl
  dsimp only at he
  rw [hζ] at he
  have hE : s.meets =ᵐ[P] E := by
    filter_upwards [hG.2.1] with ω hω
    simp only [s,reader,barFamily,hζ,Real.toNNReal_coe,mem_ofPred_eq,hω,true_and,E]
  have hv : Function.uncurry s.meeting =ᵐ[ν.prod P] Function.uncurry (meetingCut N H l) := by
    apply agree_clocks
    filter_upwards [hG.2.1] with ω hω o
    simp only [s,reader,barFamily,hζ,Real.toNNReal_coe,hω,ite_true,meetingCut]
  obtain ⟨hi,hm⟩ := real_mass hreg.meeting hreg.meeting_nonneg hv he (measure_ne_top P _)
  exact ⟨hreg.meets.nullMeasurableSet.congr hE,hi,hm.trans (measureReal_congr hE)⟩

end TetrominoDeposition.Sh.Upright.Integrals
