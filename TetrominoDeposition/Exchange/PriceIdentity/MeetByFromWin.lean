/-
Le Chen. Easy implication WinMeetPair to MeetBy, lintegral reflection on Ioo,
and per-tag Mecke in book cut time matching insEv0 / insEv1 sets.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.MeckePerTag

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma winMeetPair_imp_meetBy {n : Counts} {b : Bits} {hor : Time} {l : Ordered.Offers}
    {z : ℤ} {u : Time} {horReal : ℝ} (hu0 : 0 < (u : ℝ)) (hu_le : (u : ℝ) ≤ horReal)
    (hW : WinMeetPair n b hor l z u ((u : ℝ))) :
    PriceSample.MeetBy n b hor horReal l := by
  obtain ⟨ha, hj, e, he, hq⟩ := hW
  have hlow : max ((u : ℝ) - (e : ℝ)) 0 < (u : ℝ) := by
    apply max_lt
    · linarith
    · exact hu0
  obtain ⟨q : ℚ, hq1, hq2⟩ := exists_rat_btwn hlow
  have hq0 : (0:ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
  have hqu : (q : ℝ) < (u : ℝ) := hq2
  have hpos := hq q (lt_of_le_of_lt (le_max_left _ _) hq1) hq0 hqu
  refine ⟨q, hq0, le_trans (le_of_lt hqu) hu_le, ?_⟩
  exact hpos

lemma lintegral_Ioo_reflect (horReal : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t in Set.Ioo (0:ℝ) horReal, f (horReal - t) ∂volume) =
      ∫⁻ u in Set.Ioo (0:ℝ) horReal, f u ∂volume := by
  have hmp0 := (volume : Measure ℝ).measurePreserving_sub_left horReal
  have hmp := hmp0.restrict_preimage (s := Set.Ioo (0:ℝ) horReal) measurableSet_Ioo
  have hpre : (fun t : ℝ => horReal - t) ⁻¹' Set.Ioo (0:ℝ) horReal =
      Set.Ioo (0:ℝ) horReal := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre] at hmp
  exact hmp.lintegral_comp hf

lemma mecke_insEv_book {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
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
            (t, z) zIns} ∂volume := by
  have hm := mecke_winMeet_per_tag hMC hGood hor l z zIns
  have hM := insEvent_good_meas_fixed hMC hGood hor (hor : ℝ) hor.coe_nonneg rfl l zIns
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

end TetrominoDeposition.Exchange.PriceIdentity
