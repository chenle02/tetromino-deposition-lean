/-
Le Chen. Reduction of the sample meeting identity to the pointwise total
first-meeting count on good clocks, using per-tag Mecke identities.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.OrigCountMeas
public import TetrominoDeposition.Exchange.PriceIdentity.MeetingSumForm

@[expose] public section
noncomputable section

universe u

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma meeting_lhs_eq_of_totalCount {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}
    (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good)
    (n : ℕ) (l : Ordered.Offers)
    (hcount : ∀ ω ∈ good, totalWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l =
      (if PriceSample.MeetBy (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l
        then (1:ℝ≥0∞) else 0)) :
    (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting o ω)
        ∂Exchange.cuts (α : ℝ) ((n : ℝ) ^ (1 + ζ)) ∂P) =
      P ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meets := by
  classical
  let F := priceFamily N B (α : ℝ) W ζ g good
  have hFreg := PriceTable.DoubleRing.price_regular (W := W) (ζ := ζ) (g := g) hMC hGood n l
  have hmeas : Measurable (Function.uncurry ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meeting) :=
    hFreg.meeting
  have hhr : (((n : ℝ) ^ (1 + ζ)).toNNReal : ℝ) = (n : ℝ) ^ (1 + ζ) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hmeets_meas : MeasurableSet ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meets :=
    hFreg.meets
  have hE0 : ∀ z : ℤ, MeasurableSet {q : ℝ × Ω | q.2 ∈ good ∧
      PriceSample.insEvent (N q.2) (B q.2) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ))
        l (q.1, z) z} := by
    intro z
    have hM := insEvent_good_meas_fixed hMC hGood (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) hhr l z
    have hmap : Measurable (fun q : ℝ × Ω => ((q.1, z), q.2)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    exact hM.preimage hmap
  have hE1 : ∀ z : ℤ, MeasurableSet {q : ℝ × Ω | q.2 ∈ good ∧
      PriceSample.insEvent (N q.2) (B q.2) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ))
        l (q.1, z) (z + 1)} := by
    intro z
    have hM := insEvent_good_meas_fixed hMC hGood (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) hhr l (z + 1)
    have hmap : Measurable (fun q : ℝ × Ω => ((q.1, z), q.2)) :=
      (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    exact hM.preimage hmap
  have hMS := meeting_lhs_two_sums (P := P) (α := α) (W := W) (ζ := ζ) (g := g) n l
    hmeas hE0 hE1
  have hm0 (z : ℤ) :
      (∫⁻ ω, origWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l z z ∂P) =
        ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
          P (insEv0 N B ζ good n l t z) ∂volume := by
    have hm := mecke_insEv_book hMC hGood (((n : ℝ) ^ (1 + ζ)).toNNReal) l z z
    rw [hhr] at hm
    simpa only [origWinCount, insEv0] using hm
  have hm1 (z : ℤ) :
      (∫⁻ ω, origWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l z (z + 1) ∂P) =
        ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
          P (insEv1 N B ζ good n l t z) ∂volume := by
    have hm := mecke_insEv_book hMC hGood (((n : ℝ) ^ (1 + ζ)).toNNReal) l z (z + 1)
    rw [hhr] at hm
    simpa only [origWinCount, insEv1] using hm
  have hT : (∫⁻ ω, totalWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l ∂P) =
      ENNReal.ofReal (α : ℝ) * (
        (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv0 N B ζ good n l t z) ∂volume) +
        (∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)), P (insEv1 N B ζ good n l t z) ∂volume)) := by
    unfold totalWinCount
    rw [lintegral_tsum (f := fun z : ℤ => fun ω : Ω =>
      origWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l z z +
        origWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l z (z + 1))
      (fun z => (origWinCount_aemeasurable hMC hGood _ l z z).add
        (origWinCount_aemeasurable hMC hGood _ l z (z + 1)))]
    have hstep (z : ℤ) :
        (∫⁻ ω, origWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l z z +
            origWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l z (z + 1) ∂P) =
          (ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
              P (insEv0 N B ζ good n l t z) ∂volume) +
          (ENNReal.ofReal (α : ℝ) * ∫⁻ t in Set.Ioo (0:ℝ) ((n : ℝ) ^ (1 + ζ)),
              P (insEv1 N B ζ good n l t z) ∂volume) := by
      rw [lintegral_add_aem (origWinCount_aemeasurable hMC hGood _ l z z)
        (origWinCount_aemeasurable hMC hGood _ l z (z + 1)), hm0 z, hm1 z]
    rw [tsum_congr hstep, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← mul_add]
  rw [hMS, ← hT]
  calc
    _ = ∫⁻ ω, (((priceFamily N B (α : ℝ) W ζ g good).sample n l).meets).indicator
          (fun _ => (1:ℝ≥0∞)) ω ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hGood.2.1] with ω hωG
        rw [hcount ω hωG]
        unfold Set.indicator
        dsimp only
        by_cases hM : PriceSample.MeetBy (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l
        · have hmem : ω ∈ ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meets := ⟨hωG, hM⟩
          rw [ite_eq_left hM, ite_eq_left hmem]
        · rw [ite_eq_right hM, ite_eq_right (fun hm => hM hm.2)]
    _ = P ((priceFamily N B (α : ℝ) W ζ g good).sample n l).meets := by
        rw [lintegral_indicator hmeets_meas]
        simp

lemma meetingIdentity_of_eventual_totalCount {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}
    (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good)
    (hEv : ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers,
      ∀ ω ∈ good, totalWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l =
        (if PriceSample.MeetBy (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l
          then (1:ℝ≥0∞) else 0)) :
    (priceFamily N B (α : ℝ) W ζ g good).MeetingIdentity P := by
  unfold Family.MeetingIdentity Family.Uniformly
  filter_upwards [hEv] with n hn
  intro l hl
  exact meeting_lhs_eq_of_totalCount (α := α) (W := W) (ζ := ζ) (g := g) hMC hGood n l (hn l)

end TetrominoDeposition.Exchange.PriceIdentity
