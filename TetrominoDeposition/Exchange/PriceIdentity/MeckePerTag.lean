/-
Le Chen. Per-tag Poisson insertion formula for WinMeetPair on original fields and
insEvent probabilities, via Cell.insertion and a global field test.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeWinMeet
public import TetrominoDeposition.Exchange.PriceTable.InsertGood
public import TetrominoDeposition.Cell.InsertClosure
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

universe u

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma intensity_true_eq_ofReal (α : unitInterval) :
    ((intensity α true : ℝ≥0∞)) = ENNReal.ofReal (α : ℝ) := by
  rw [ENNReal.ofReal_eq_coe_nnreal α.property.1]
  simp [intensity, fraction]
  rfl

lemma insEvent_good_meas_fixed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {ζ : ℝ} {good : Set Ω} (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good)
    (hor : Time) (horReal : ℝ) (hhr0 : 0 ≤ horReal) (hhor : (hor : ℝ) = horReal)
    (l : Ordered.Offers) (zIns : ℤ) :
    MeasurableSet {p : Cut × Ω | p.2 ∈ good ∧
      PriceSample.insEvent (N p.2) (B p.2) hor horReal l p.1 zIns} := by
  have hSgood : MeasurableSet good := hGood.1
  have hg : ∀ ω ∈ good, Graphical.good (N ω) := hGood.2.2.1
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

lemma mecke_winMeet_per_tag {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {ζ : ℝ} {good : Set Ω} (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good)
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
    filter_upwards [hGood.2.1] with ω hωG
    apply Finset.sum_congr rfl
    intro k hk
    have hgn : Graphical.good (N ω) := hGood.2.2.1 ω hωG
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
      have hM := insEvent_good_meas_fixed hMC hGood hor (hor : ℝ) hhr0 rfl l zIns
      have hπ : Measurable (fun ω : Ω => (((hor : ℝ) - t, z), ω)) :=
        measurable_const.prodMk measurable_id
      exact hM.preimage hπ
    have hconv : (∫⁻ ω, F (insertAt (zIns, true) t.toNNReal (fieldOf (N ω) (B ω)), t.toNNReal) ∂P) =
        ∫⁻ ω, ({ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) hor (hor : ℝ) l
          ((hor : ℝ) - t, z) zIns}.indicator (fun _ => (1:ℝ≥0∞))) ω ∂P := by
      apply lintegral_congr_ae
      have hring : ∀ᵐ ω ∂P, ∀ a : ℤ, ¬ ring (N ω) a t.toNNReal :=
        ae_all_iff.mpr (fun a : ℤ => quiet_at hMC.1 a t.toNNReal)
      filter_upwards [hGood.2.1, hring] with ω hωG hq
      have hgn : Graphical.good (N ω) := hGood.2.2.1 ω hωG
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

end TetrominoDeposition.Exchange.PriceIdentity
