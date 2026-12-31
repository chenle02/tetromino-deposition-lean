/-
Le Chen. Retain the independent data while averaging the single draw. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.LawFiber

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {Ω S Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Y} [IsProbabilityMeasure ν]
  {σ : Measure S} [IsProbabilityMeasure σ]

/-- Keep the original input and auxiliary data fixed while integrating
the independent seed. -/
lemma law_rotate (P : Measure Ω) [IsProbabilityMeasure P]
    (σ : Measure S) [IsProbabilityMeasure σ] (ν : Measure Y) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : (Ω × Y) × S => ((w.1.1,w.2),w.1.2))
      ((P.prod ν).prod σ) ((P.prod σ).prod ν) := by
  have hs : MeasurePreserving Prod.swap (ν.prod σ) (σ.prod ν) :=
    Measure.measurePreserving_swap
  have ht := ((MeasurePreserving.id P).prod hs).comp (measurePreserving_prodAssoc P ν σ)
  exact (MeasurePreserving.symm _ (measurePreserving_prodAssoc P σ ν)).comp ht

lemma law_compare {g : Ω × Y → ℝ≥0∞} {G : (Ω × S) × Y → ℝ≥0∞}
    (mg : Measurable G) (U : Ω → Set S) (mu : ∀ x, MeasurableSet (U x))
    (hs : ∀ᵐ w ∂P.prod ν, g w ≠ 0 → 1/2 ≤ σ.real (U w.1))
    (hc : ∀ᵐ w ∂(P.prod σ).prod ν,
      g (w.1.1,w.2) ≠ 0 → w.1.2 ∈ U w.1.1 → g (w.1.1,w.2) ≤ G w) :
    (∫⁻ w, g w ∂P.prod ν) ≤ 2 * ∫⁻ w, G w ∂(P.prod σ).prod ν := by
  have hr := law_rotate P σ ν
  have h := Measure.ae_ae_of_ae_prod (hr.quasiMeasurePreserving.ae hc)
  have m : Measurable (fun w : (Ω × Y) × S => G ((w.1.1,w.2),w.1.2)) :=
    mg.comp hr.measurable
  rw [← hr.lintegral_comp mg, lintegral_prod _ m.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hs,h] with w hw h'
  by_cases h₀ : g w = 0
  · exact h₀.le.trans bot_le
  exact law_fiber (mu w.1) (hw h₀) (h'.mono fun _ hh => hh h₀)

end TetrominoDeposition.Shells.Count
