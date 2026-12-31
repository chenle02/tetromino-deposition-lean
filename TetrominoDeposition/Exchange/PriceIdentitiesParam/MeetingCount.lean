/-
First-meeting count on `good` and the meeting identity (Tonelli + per-tag Mecke)
for `priceFamilyP` at arbitrary horizon `horFn n` (`GoodSetP`), adapting X02's
count and meeting proofs.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentitiesParam.SampleFacts
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeJumpClose
public import TetrominoDeposition.Exchange.PriceIdentity.MeetingFromCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

universe u

namespace PriceIdentity

namespace D1

open Exchange.D1 PriceTable

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {W : ℕ → ℝ} {g : ℝ}
  {horFn : ℕ → ℝ} {slackCap siteCap : ℕ → ℝ → ℝ} {cell : ℝ} {good : Set Ω}

omit [IsProbabilityMeasure P] in
lemma insEvent_good_meas_fixedP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hor : Time) (horReal : ℝ) (hhr0 : 0 ≤ horReal) (hhor : (hor : ℝ) = horReal)
    (l : Ordered.Offers) (zIns : ℤ) :
    MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 zIns} := by
  have hSgood : MeasurableSet good := hGP.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGP.2.2.1
  have hD := MeetingR.insR2Domain_meas hSgood hMC.1.1 hg hor horReal
  have key : MeasurableSet {p : Cut × Ω | p ∈ MeetingR.insR2Domain hor horReal N good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 zIns} := by
    have h0 : ∀ p : MeetingR.insR2Domain hor horReal N good, 0 < horReal - p.1.1.1 := by
      rintro ⟨p, hp1, hp2⟩
      by_contra h
      exact hp2 (Or.inl ⟨hp1, not_lt.mp h⟩)
    have h := PriceTable.DoubleRing.insEvent_value
      (X := MeetingR.insR2Domain hor horReal N good)
      (N := fun p => N p.1.2) (B := fun p => B p.1.2) (o := fun p => p.1.1)
      (hMC.1.1.comp (measurable_snd.comp measurable_subtypeVal))
      (hMC.2.1.comp (measurable_snd.comp measurable_subtypeVal)) (fun p => hg _ p.2.1)
      (measurable_fst.comp measurable_subtypeVal) hor horReal l h0
      (zf := fun _ => zIns) measurable_const
    have hi := hD.subtype_image (measurableSet_setOfPred.mpr h)
    convert hi using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have hD1m := MeetingR.insR1Domain_meas hSgood hMC.1.1 hg hor horReal
  exact insEvent_good_meas_of_parts (hor := hor) (horReal := horReal) (l := l)
    hMC.1.1 hMC.2.1 hSgood hg hhr0 hhor hD1m (fun _ => zIns) measurable_const key

lemma mecke_winMeet_per_tagP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hor : Time) (l : Ordered.Offers) (z zIns : ℤ) :
    (∫⁻ ω, ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
        (if WinMeetPair (N ω) (B ω) hor l z
            (point (fieldOf (N ω) (B ω)) (zIns, true) hor k)
            (((point (fieldOf (N ω) (B ω)) (zIns, true) hor k) : Time) : ℝ)
          then (1:ℝ≥0∞) else 0) ∂P) =
      ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) (hor : ℝ),
        P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l
            ((hor : ℝ) - t, z) zIns} ∂volume := by
  classical
  have hhr0 : 0 ≤ (hor : ℝ) := hor.coe_nonneg
  obtain ⟨F, hFm, hFonG⟩ := exists_field_test (hor := hor) (l := l) (z := z)
    {q : ClockField × Time | Graphical.good (countsOf q.1)} (fun q hq => hq)
  obtain ⟨hIm, hIF⟩ := Cell.insertion α Ω P N B hMC (zIns, true) hor
  have hEq := hIF F hFm
  dsimp only at hEq
  have hL : (∫⁻ ω, ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
      F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k) ∂P) =
      (∫⁻ ω, ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
        (if WinMeetPair (N ω) (B ω) hor l z
            (point (fieldOf (N ω) (B ω)) (zIns, true) hor k)
            (((point (fieldOf (N ω) (B ω)) (zIns, true) hor k) : Time) : ℝ)
          then (1:ℝ≥0∞) else 0) ∂P) := by
    apply lintegral_congr_ae
    filter_upwards [hGP.2.1] with ω hωG
    apply Finset.sum_congr rfl
    intro k hk
    have hgn : Graphical.good (N ω) := hGP.2.2.1 ω hωG
    have hreg : regular (N ω) := hgn.1
    set uk : Time := point (fieldOf (N ω) (B ω)) (zIns, true) hor k with huk
    have huk_le : uk ≤ hor :=
      arrival_horizon (fun i => fieldOf (N ω) (B ω) (i, true)) zIns hor k
    have hqG : (fieldOf (N ω) (B ω), uk) ∈
        {q : ClockField × Time | Graphical.good (countsOf q.1)} := by
      show Graphical.good (countsOf (fieldOf (N ω) (B ω)))
      rw [countsOf_fieldOf hreg (B ω)]
      exact hgn
    rw [hFonG _ hqG]
    dsimp only
    have hiff := winMeetPair_field_decode hreg (B ω) hor l z uk huk_le
    by_cases hW : WinMeetPair (N ω) (B ω) hor l z uk ((uk : ℝ))
    · rw [ite_eq_left (hiff.mpr hW), ite_eq_left hW]
    · rw [ite_eq_right (fun h => hW (hiff.mp h)), ite_eq_right hW]
  have hInner (t : ℝ) (htI : t ∈ Set.Ioo (0:ℝ) (hor : ℝ)) :
      (∫⁻ ω, F (insertAt (zIns, true) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal) ∂P) =
        P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l
            ((hor : ℝ) - t, z) zIns} := by
    have hSm : MeasurableSet {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor
        (hor : ℝ) l ((hor : ℝ) - t, z) zIns} := by
      have hM := insEvent_good_meas_fixedP hMC hGP hor (hor : ℝ) hhr0 rfl l zIns
      have hπ : Measurable (fun ω : Ω => (((hor : ℝ) - t, z), ω)) :=
        measurable_const.prodMk measurable_id
      exact hM.preimage hπ
    have hconv : (∫⁻ ω, F (insertAt (zIns, true) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal) ∂P) =
        ∫⁻ ω, ({ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l
          ((hor : ℝ) - t, z) zIns}.indicator (fun _ => (1:ℝ≥0∞))) ω ∂P := by
      apply lintegral_congr_ae
      have hring : ∀ᵐ ω ∂P, ∀ a : ℤ, ¬ ring (N ω) a t.toNNReal :=
        ae_all_iff.mpr (fun a : ℤ => quiet_at hMC.1 a t.toNNReal)
      filter_upwards [hGP.2.1, hring] with ω hωG hq
      have hgn : Graphical.good (N ω) := hGP.2.2.1 ω hωG
      have huTpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr htI.1
      have hcre : (t.toNNReal : ℝ) ≤ (hor : ℝ) := by
        rw [Real.coe_toNNReal _ (le_of_lt htI.1)]
        exact htI.2.le
      have huTle : t.toNNReal ≤ hor := by exact_mod_cast hcre
      have hreg' : regular (Ages.Insert.addRing zIns t.toNNReal (N ω)) :=
        Ages.Insert.regular_add hgn.1 huTpos hq
      have hqG : (insertAt (zIns, true) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal) ∈
          {q : ClockField × Time | Graphical.good (countsOf q.1)} := by
        show Graphical.good (countsOf (insertAt (zIns, true) t.toNNReal (fieldOf (N ω) (B ω))))
        rw [insertAt_eq_fieldOf hgn.1 (B ω) zIns t.toNNReal, countsOf_fieldOf hreg' _]
        exact PriceTable.InsertChain.good_addRing hgn huTpos hq
      rw [hFonG _ hqG]
      dsimp only
      have hiff2 := insertAt_winMeetPair_iff (b := B ω) (zIns := zIns) hgn huTpos hq huTle (hor : ℝ) l z
        (((hor : ℝ) - t, z)) (by rw [Real.coe_toNNReal _ (le_of_lt htI.1)]) rfl
      by_cases hI : PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l ((hor : ℝ) - t, z) zIns
      · rw [ite_eq_left (hiff2.mpr hI)]
        unfold Set.indicator
        rw [ite_eq_left ⟨hωG, hI⟩]
      · rw [ite_eq_right (fun h => hI (hiff2.mp h))]
        unfold Set.indicator
        rw [ite_eq_right (fun hm => hI hm.2)]
    calc
      _ = _ := hconv
      _ = P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l
          ((hor : ℝ) - t, z) zIns} := by
        rw [lintegral_indicator hSm]
        simp
  have hR : (∫⁻ t in Set.Ioc (0:ℝ) (hor : ℝ),
      ∫⁻ ω, F (insertAt (zIns, true) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal) ∂P) =
      ∫⁻ t in Set.Ioo (0:ℝ) (hor : ℝ),
        P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l
          ((hor : ℝ) - t, z) zIns} ∂volume := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hInner t ht
  rw [hL] at hEq
  rw [hR, intensity_true_eq_ofReal α] at hEq
  exact hEq

lemma mecke_insEv_bookP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hor : Time) (l : Ordered.Offers) (z zIns : ℤ) :
    (∫⁻ ω, ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
        (if WinMeetPair (N ω) (B ω) hor l z
            (point (fieldOf (N ω) (B ω)) (zIns, true) hor k)
            (((point (fieldOf (N ω) (B ω)) (zIns, true) hor k) : Time) : ℝ)
          then (1:ℝ≥0∞) else 0) ∂P) =
      ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) (hor : ℝ),
        P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l
            (t, z) zIns} ∂volume := by
  have hm := mecke_winMeet_per_tagP hMC hGP hor l z zIns
  have hM := insEvent_good_meas_fixedP hMC hGP hor (hor : ℝ) hor.coe_nonneg rfl l zIns
  have hmap : Measurable (fun q : ℝ × Ω => (((q.1, z)), q.2)) := by fun_prop
  have hMsec : MeasurableSet {q : ℝ × Ω | q.2 ∈ good ∧
      PriceSample.insEvent (N q.2) (B q.2) hor (hor : ℝ) l (q.1, z) zIns} := hM.preimage hmap
  have hf : Measurable (fun u : ℝ =>
      P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l (u, z) zIns}) := by
    have hm := measurable_measure_prodMk_left (ν := P) hMsec
    exact hm
  have hreflect := lintegral_Ioo_reflect (hor : ℝ) hf
  rw [hreflect] at hm
  exact hm

omit [IsProbabilityMeasure P] in
lemma origWinCount_aemeasurableP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hor : Time) (l : Ordered.Offers) (z zIns : ℤ) :
    AEMeasurable (fun ω : Ω => origWinCount (N ω) (B ω) hor l z zIns) P := by
  classical
  have hmc : Measurable (fun ω : Ω => fieldOf (N ω) (B ω)) := clocks_meas hMC
  obtain ⟨F, hFm, hFonG⟩ := exists_field_test (hor := hor) (l := l) (z := z)
    {q : ClockField × Time | Graphical.good (countsOf q.1)} (fun q hq => hq)
  have hg : Measurable (fun ω : Ω => fieldOf (N ω) (B ω) (zIns, true) hor) :=
    (measurable_pi_apply hor).comp ((measurable_pi_apply (zIns, true)).comp hmc)
  have hvalm (k : ℕ) : Measurable (fun ω : Ω =>
      F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k)) := by
    apply hFm.comp
    exact hmc.prodMk ((point_meas (zIns, true) hor k).comp hmc)
  have htsum : Measurable (fun ω : Ω => ∑' k : ℕ,
      if k < fieldOf (N ω) (B ω) (zIns, true) hor then
        F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k) else 0) := by
    apply Measurable.tsum
    intro k
    exact Measurable.ite (measurableSet_lt measurable_const hg) (hvalm k) measurable_const
  have hfsum_eq (ω : Ω) : (∑' k : ℕ,
      if k < fieldOf (N ω) (B ω) (zIns, true) hor then
        F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k) else 0) =
      ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
        F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k) := by
    calc
      _ = ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
            (if k < fieldOf (N ω) (B ω) (zIns, true) hor then
              F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k) else 0) := by
          exact tsum_eq_sum (by
            intro b hb
            rw [Finset.mem_range] at hb
            rw [ite_eq_right (not_lt.mpr (le_of_not_gt hb))])
      _ = _ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ite_eq_left (Finset.mem_range.mp hk)]
  have htsum2 : Measurable (fun ω : Ω => ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
      F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k)) := by
    have h1 : (fun ω : Ω => ∑' k : ℕ,
        if k < fieldOf (N ω) (B ω) (zIns, true) hor then
          F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k) else 0) =
        (fun ω : Ω => ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
          F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k)) := funext hfsum_eq
    rw [← h1]
    exact htsum
  have hae : (fun ω : Ω => ∑ k ∈ Finset.range (fieldOf (N ω) (B ω) (zIns, true) hor),
      F (fieldOf (N ω) (B ω), point (fieldOf (N ω) (B ω)) (zIns, true) hor k)) =ᵐ[P]
      (fun ω : Ω => origWinCount (N ω) (B ω) hor l z zIns) := by
    filter_upwards [hGP.2.1] with ω hωG
    unfold origWinCount
    apply Finset.sum_congr rfl
    intro k hk
    have hgn : Graphical.good (N ω) := hGP.2.2.1 ω hωG
    have hreg : regular (N ω) := hgn.1
    set uk : Time := point (fieldOf (N ω) (B ω)) (zIns, true) hor k with huk
    have huk_le : uk ≤ hor :=
      arrival_horizon (fun i => fieldOf (N ω) (B ω) (i, true)) zIns hor k
    have hqG : (fieldOf (N ω) (B ω), uk) ∈
        {q : ClockField × Time | Graphical.good (countsOf q.1)} := by
      show Graphical.good (countsOf (fieldOf (N ω) (B ω)))
      rw [countsOf_fieldOf hreg (B ω)]
      exact hgn
    rw [hFonG _ hqG]
    dsimp only
    have hiff := winMeetPair_field_decode hreg (B ω) hor l z uk huk_le
    by_cases hW : WinMeetPair (N ω) (B ω) hor l z uk ((uk : ℝ))
    · rw [ite_eq_left (hiff.mpr hW), ite_eq_left hW]
    · rw [ite_eq_right (fun h => hW (hiff.mp h)), ite_eq_right hW]
  exact ⟨_, htsum2, hae.symm⟩

omit [IsProbabilityMeasure P] in
lemma firstMeetingCountP_at (hGP : GoodSetP P N B horFn good) (horReal : ℝ) (hhr0 : 0 ≤ horReal)
    (l : Ordered.Offers) (hlj : ∀ k : Fin l.size, l.site k < l.j) :
    ∀ ω ∈ good, totalWinCount (N ω) (B ω) horReal.toNNReal l =
      (if PriceSample.MeetBy (N ω) (B ω) horReal.toNNReal horReal l then (1 : ℝ≥0∞) else 0) := by
  intro ω hωG
  have hgn : Graphical.good (N ω) := hGP.2.2.1 ω hωG
  have hhor : ((horReal.toNNReal : Time) : ℝ) = horReal := Real.coe_toNNReal _ hhr0
  by_cases hM : PriceSample.MeetBy (N ω) (B ω) horReal.toNNReal horReal l
  · rw [ite_eq_left hM]
    obtain ⟨u, hu0, huhor, hW₀, hEl, huniq⟩ := exists_uStar_of_meetBy hgn hhor l hlj hM
    exact totalWinCount_eq_one_on_meet hgn.1 hu0 huhor hW₀ hEl huniq
  · rw [ite_eq_right hM]
    exact totalWinCount_eq_zero_of_not_meetBy hgn.1 hhor hM

omit [IsProbabilityMeasure P] in
lemma meeting_innerP (n : ℕ) (l : Ordered.Offers) (o : Cut)
    (hE0 : MeasurableSet {ω : Ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o o.2})
    (hE1 : MeasurableSet {ω : Ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o (o.2 + 1)}) :
    (∫⁻ ω, ENNReal.ofReal (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting o ω) ∂P) =
      P {ω : Ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o o.2} +
        P {ω : Ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o (o.2 + 1)} := by
  let E0 : Set Ω := {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o o.2}
  let E1 : Set Ω := {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o (o.2 + 1)}
  have hE0m : MeasurableSet E0 := hE0
  have hE1m : MeasurableSet E1 := hE1
  have hof (ω : Ω) : ENNReal.ofReal (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting o ω) =
      E0.indicator (fun _ => (1:ℝ≥0∞)) ω + E1.indicator (fun _ => (1:ℝ≥0∞)) ω := by
    by_cases hw : ω ∈ good <;>
      by_cases h0 : PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o o.2 <;>
      by_cases h1 : PriceSample.insEvent (N ω) (B ω) (horFn n).toNNReal (horFn n) l o (o.2 + 1) <;>
      simp [E0, E1, PriceSample.meetCount, priceFamilyP, hw, h0, h1]
    norm_num
  have hf0 : Measurable (E0.indicator (fun _ => (1:ℝ≥0∞))) := Measurable.indicator measurable_const hE0m
  have hf1 : Measurable (E1.indicator (fun _ => (1:ℝ≥0∞))) := Measurable.indicator measurable_const hE1m
  have hfun : (fun ω => ENNReal.ofReal (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting o ω)) =
      (fun ω => E0.indicator (fun _ => (1:ℝ≥0∞)) ω + E1.indicator (fun _ => (1:ℝ≥0∞)) ω) := funext hof
  rw [hfun, lintegral_add_left hf0]
  have hi0 : (∫⁻ ω, E0.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P) = P E0 := by
    rw [lintegral_indicator hE0m]
    simp
  have hi1 : (∫⁻ ω, E1.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P) = P E1 := by
    rw [lintegral_indicator hE1m]
    simp
  rw [hi0, hi1]

lemma meeting_lhs_two_sumsP (s : Sample Ω) (S0 S1 : ℝ → ℤ → Set Ω) (H : ℝ)
    (hmeas : Measurable (Function.uncurry s.meeting))
    (hinner : ∀ t : ℝ, ∀ z : ℤ, (∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P) =
      P (S0 t z) + P (S1 t z))
    (hmA : ∀ z : ℤ, Measurable (fun t : ℝ => P (S0 t z)))
 :
    (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂cuts (α : ℝ) H ∂P) =
      ENNReal.ofReal (α : ℝ) *
        ((∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S0 t z) ∂volume) +
         (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S1 t z) ∂volume)) := by
  have hbase := meeting_cuts_tonelli s P α H hmeas
  have htsum : (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H,
        ∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P ∂volume) =
      (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S0 t z) ∂volume) +
        (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S1 t z) ∂volume) := by
    calc
      _ = ∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, (P (S0 t z) + P (S1 t z)) ∂volume := by
          apply tsum_congr
          intro z
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall fun t => hinner t z
      _ = _ := by
          rw [← tsum_add]
          apply tsum_congr
          intro z
          exact lintegral_add_left (hmA z) _
  rw [hbase, htsum]

lemma meeting_lhs_eq_of_totalCountP (hMC : MarkedClocks α P N B) (hGP : GoodSetP P N B horFn good)
    (hhorAll : ∀ m, 0 ≤ horFn m) (n : ℕ) (l : Ordered.Offers)
    (hcount : ∀ ω ∈ good, totalWinCount (N ω) (B ω) (horFn n).toNNReal l =
      (if PriceSample.MeetBy (N ω) (B ω) (horFn n).toNNReal (horFn n) l then (1:ℝ≥0∞) else 0)) :
    (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meeting o ω)
        ∂cuts (α : ℝ) (horFn n) ∂P) =
      P (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meets) := by
  classical
  let H : ℝ := horFn n
  have hH0 : 0 ≤ H := hhorAll n
  let s : Sample Ω := (priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l
  have hFreg := regularP (W := W) (g := g) (slackCap := slackCap) (siteCap := siteCap) (cell := cell) hMC hGP hhorAll n l
  have hmeas : Measurable (Function.uncurry s.meeting) := hFreg.meeting
  have hhr : (H.toNNReal : Time) = H := Real.coe_toNNReal _ hH0
  have hmeets_meas : MeasurableSet s.meets := hFreg.meets
  let S0 (t : ℝ) (z : ℤ) : Set Ω := {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) H.toNNReal H l (t, z) z}
  let S1 (t : ℝ) (z : ℤ) : Set Ω := {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) H.toNNReal H l (t, z) (z + 1)}
  have hE0 : ∀ z : ℤ, MeasurableSet {q : ℝ × Ω | q.2 ∈ good ∧
      PriceSample.insEvent (N q.2) (B q.2) (H.toNNReal) H
        l (q.1, z) z} := by
    intro z
    have hM := insEvent_good_meas_fixedP hMC hGP (H.toNNReal) H
      (hH0) hhr l z
    have hmap : Measurable (fun q : ℝ × Ω => ((q.1, z), q.2)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    exact hM.preimage hmap
  have hE1 : ∀ z : ℤ, MeasurableSet {q : ℝ × Ω | q.2 ∈ good ∧
      PriceSample.insEvent (N q.2) (B q.2) (H.toNNReal) H
        l (q.1, z) (z + 1)} := by
    intro z
    have hM := insEvent_good_meas_fixedP hMC hGP (H.toNNReal) H
      (hH0) hhr l (z + 1)
    have hmap : Measurable (fun q : ℝ × Ω => ((q.1, z), q.2)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    exact hM.preimage hmap

  have hE0sec (t : ℝ) (z : ℤ) : MeasurableSet {ω : Ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) H.toNNReal H l (t, z) z} := by
    have hπ : Measurable (fun ω : Ω => (t, ω)) := by fun_prop
    exact (hE0 z).preimage hπ
  have hE1sec (t : ℝ) (z : ℤ) : MeasurableSet {ω : Ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) H.toNNReal H l (t, z) (z + 1)} := by
    have hπ : Measurable (fun ω : Ω => (t, ω)) := by fun_prop
    exact (hE1 z).preimage hπ
  have hinner (t : ℝ) (z : ℤ) : (∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P) =
      P (S0 t z) + P (S1 t z) :=
    meeting_innerP n l (t, z) (hE0sec t z) (hE1sec t z)
  have hmA (z : ℤ) : Measurable (fun t : ℝ => P (S0 t z)) :=
    measurable_measure_prodMk_left (ν := P) (hE0 z)
  have hMS : (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂cuts (α : ℝ) H ∂P) =
      ENNReal.ofReal (α : ℝ) *
        ((∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S0 t z) ∂volume) +
         (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S1 t z) ∂volume)) :=
    meeting_lhs_two_sumsP s S0 S1 H hmeas hinner hmA
  have hm0 (z : ℤ) :
      (∫⁻ ω, origWinCount (N ω) (B ω) (H.toNNReal) l z z ∂P) =
        ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) H,
          P (S0 t z) ∂volume := by
    have hm := mecke_insEv_bookP hMC hGP (H.toNNReal) l z z
    rw [hhr] at hm
    simpa only [origWinCount, S0] using hm
  have hm1 (z : ℤ) :
      (∫⁻ ω, origWinCount (N ω) (B ω) (H.toNNReal) l z (z + 1) ∂P) =
        ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) H,
          P (S1 t z) ∂volume := by
    have hm := mecke_insEv_bookP hMC hGP (H.toNNReal) l z (z + 1)
    rw [hhr] at hm
    simpa only [origWinCount, S1] using hm
  have hT : (∫⁻ ω, totalWinCount (N ω) (B ω) (H.toNNReal) l ∂P) =
      ENNReal.ofReal (α : ℝ) * (
        (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S0 t z) ∂volume) +
        (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) H, P (S1 t z) ∂volume)) := by
    unfold totalWinCount
    rw [lintegral_tsum (f := fun z : ℤ => fun ω : Ω =>
      origWinCount (N ω) (B ω) (H.toNNReal) l z z +
        origWinCount (N ω) (B ω) (H.toNNReal) l z (z + 1))
      (fun z => (origWinCount_aemeasurableP hMC hGP _ l z z).add
        (origWinCount_aemeasurableP hMC hGP _ l z (z + 1)))]
    have hstep (z : ℤ) :
        (∫⁻ ω, origWinCount (N ω) (B ω) (H.toNNReal) l z z +
            origWinCount (N ω) (B ω) (H.toNNReal) l z (z + 1) ∂P) =
          (ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) H,
              P (S0 t z) ∂volume) +
          (ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) H,
              P (S1 t z) ∂volume) := by
      rw [lintegral_add_aem (origWinCount_aemeasurableP hMC hGP _ l z z)
        (origWinCount_aemeasurableP hMC hGP _ l z (z + 1)), hm0 z, hm1 z]
    rw [tsum_congr hstep, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_add]
  change (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂cuts (α : ℝ) H ∂P) = P s.meets
  rw [hMS, ← hT]
  calc
    _ = ∫⁻ ω, (((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meets).indicator
          (fun _ => (1:ℝ≥0∞)) ω ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hGP.2.1] with ω hωG
        rw [hcount ω hωG]
        unfold Set.indicator
        dsimp only
        by_cases hM : PriceSample.MeetBy (N ω) (B ω) (H.toNNReal) H l
        · have hmem : ω ∈ ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meets := ⟨hωG, hM⟩
          rw [ite_eq_left hM, ite_eq_left hmem]
        · rw [ite_eq_right hM, ite_eq_right (fun hm => hM hm.2)]
    _ = P ((priceFamilyP N B (α : ℝ) horFn W g slackCap siteCap cell good).sample n l).meets := by
        rw [lintegral_indicator hmeets_meas]
        simp [s]

end D1

end PriceIdentity

end TetrominoDeposition.Exchange
