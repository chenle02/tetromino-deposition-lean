module

public import TetrominoDeposition.Cell.DirectionTarget
public import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.Direction

/-- A strict tail majorant bounds the nonnegative integral before
integrability of the random variable has been established. -/
lemma tail_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {G : ℝ → ℝ≥0∞}
    (hX : AEMeasurable X P) (hn : 0 ≤ᵐ[P] X)
    (ht : ∀ z > 0, P {ω | z < X ω} ≤ G z) :
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤ ∫⁻ z in Ioi 0, G z := by
  rw [lintegral_eq_lintegral_meas_lt P hn hX]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    measurableSet_Ioi] with z hz
  exact ht z hz

/-- A finite strict tail majorant gives integrability. -/
lemma integrable_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {G : ℝ → ℝ≥0∞}
    (hX : AEMeasurable X P) (hn : 0 ≤ᵐ[P] X)
    (ht : ∀ z > 0, P {ω | z < X ω} ≤ G z)
    (hG : (∫⁻ z in Ioi 0, G z) < ∞) : Integrable X P :=
  ⟨hX.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2
    ((tail_lintegral hX hn ht).trans_lt hG)⟩

end TetrominoDeposition.Cell.Direction
