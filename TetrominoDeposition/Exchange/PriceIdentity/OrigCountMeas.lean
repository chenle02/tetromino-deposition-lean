/-
Le Chen. Original-launch WinMeetPair count and its P-AEMeasurable property.
-/

module
public import TetrominoDeposition.Exchange.PriceCoresTarget
public import TetrominoDeposition.Exchange.PriceIdentity.MeetByFromWin
public import TetrominoDeposition.Cell.Distinguish

@[expose] public section
noncomputable section

universe u

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma lintegral_add_aem {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x + g x ∂μ) = (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) := by
  calc
    (∫⁻ x, f x + g x ∂μ) = ∫⁻ x, hf.mk f x + hg.mk g x ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x h1 h2
        rw [h1, h2]
    _ = (∫⁻ x, hf.mk f x ∂μ) + (∫⁻ x, hg.mk g x ∂μ) :=
        lintegral_add_left hf.measurable_mk _
    _ = (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) := by
        rw [lintegral_congr_ae hf.ae_eq_mk, lintegral_congr_ae hg.ae_eq_mk]

lemma origWinCount_aemeasurable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}
    {ζ : ℝ} {good : Set Ω} (hMC : MarkedClocks α P N B) (hGood : GoodSet P N B ζ good)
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
    filter_upwards [hGood.2.1] with ω hωG
    unfold origWinCount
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
  exact ⟨_, htsum2, hae.symm⟩

end TetrominoDeposition.Exchange.PriceIdentity
