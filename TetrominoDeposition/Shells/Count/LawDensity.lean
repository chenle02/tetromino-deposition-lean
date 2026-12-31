/-
Le Chen. Transfer the density and attainment through one changed record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {Ω S Y : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Y} [IsProbabilityMeasure ν]
  {σ : Measure S} [IsProbabilityMeasure σ] {μ : Measure AxisZ}
  {f : Ω → AxisZ} {out : AxisZ × S → AxisZ} {K : ℝ≥0∞}

/-- Use the output density on original samples, without detaching
the independent data from the test. -/
lemma law_density (hf : MeasurePreserving f P μ) (ho : Measurable out)
    (hdens : ∀ g : AxisZ × Y → ℝ≥0∞, Measurable g →
      (∫⁻ w, g (Prod.map out id w) ∂(μ.prod σ).prod ν) ≤ K * ∫⁻ w, g w ∂μ.prod ν)
    (g : AxisZ × Y → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, g (out (f w.1.1,w.1.2),w.2) ∂(P.prod σ).prod ν) ≤
      K * ∫⁻ w, g w ∂μ.prod ν := by
  have h := (hf.prod (MeasurePreserving.id σ)).prod (MeasurePreserving.id ν)
  exact (h.lintegral_comp (hg.comp (ho.prodMap measurable_id))).trans_le (hdens g hg)

/-- A full-probability event for the unmodified law also holds at the output. -/
lemma law_transfer {T : Set (AxisZ × Y)} (hf : MeasurePreserving f P μ)
    (ho : Measurable out) (mt : MeasurableSet T)
    (hdens : ∀ g : AxisZ × Y → ℝ≥0∞, Measurable g →
      (∫⁻ w, g (Prod.map out id w) ∂(μ.prod σ).prod ν) ≤ K * ∫⁻ w, g w ∂μ.prod ν)
    (ht : ∀ᵐ w ∂P.prod ν, (f w.1,w.2) ∈ T) :
    ∀ᵐ w ∂(P.prod σ).prod ν, (out (f w.1.1,w.1.2),w.2) ∈ T := by
  let g := Tᶜ.indicator (fun _ => (1:ℝ≥0∞))
  have mg : Measurable g := measurable_const.indicator mt.compl
  have hg : (∫⁻ w, g w ∂μ.prod ν) = 0 := by
    rw [← (hf.prod (MeasurePreserving.id ν)).lintegral_comp mg]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ht] with w hw
    change g (f w.1,w.2) = 0
    simp [g,hw]
  have h := law_density hf ho hdens g mg
  rw [hg,mul_zero] at h
  have hm : Measurable (fun w : (Ω × S) × Y => g (out (f w.1.1,w.1.2),w.2)) :=
    mg.comp ((ho.comp (hf.measurable.prodMap measurable_id)).prodMap measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hm).mp (le_bot_iff.mp h)] with w hw
  by_contra hn
  change g (out (f w.1.1,w.1.2),w.2) = 0 at hw
  simp [g,hn] at hw

end TetrominoDeposition.Shells.Count
