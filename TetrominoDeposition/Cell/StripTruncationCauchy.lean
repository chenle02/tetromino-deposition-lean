/-
Le Chen. Cauchy–Schwarz for the conditional error and two energies. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripTruncationTarget
public import TetrominoDeposition.Cell.PairingCost
public import TetrominoDeposition.Cell.StripIntegralAverage

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripTruncation

variable {ρ : Measure Film}
  {A B L : Film → ℝ}

lemma root_two (ha : Integrable A ρ) (hna : ∀ f, 0 ≤ A f) :
    MemLp (fun f => Real.sqrt (A f)) 2 ρ ∧
    (∫ f, Real.sqrt (A f) ^ 2 ∂ρ) = ∫ f, A f ∂ρ := by
  have hm := (Real.continuous_sqrt.measurable.comp_aemeasurable ha.aemeasurable)
  have h : (fun f => Real.sqrt (A f) ^ 2) = A := funext fun f => Real.sq_sqrt (hna f)
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (h.symm ▸ ha),
    by rw [h]⟩

/-- Take square roots before integrating the bounds on individual exteriors. -/
lemma cauchy (hl : Integrable L ρ) (ha : Integrable A ρ) (hb : Integrable B ρ)
    (hna : ∀ f, 0 ≤ A f) (hnb : ∀ f, 0 ≤ B f)
    (h : ∀ᵐ f ∂ρ, |L f|^2 ≤ A f * B f) :
    |∫ f, L f ∂ρ|^2 ≤ (∫ f, A f ∂ρ) * (∫ f, B f ∂ρ) := by
  obtain ⟨hx, ex⟩ := root_two ha hna
  obtain ⟨hy, ey⟩ := root_two hb hnb
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
    (pairing_bound hx hy ex.le ey.le)
  refine abs_integral_le_integral_abs.trans (le_trans ?_ (le_abs_self _))
  refine integral_mono_ae hl.abs (hx.integrable_mul hy) ?_
  filter_upwards [h] with f hf
  have he := Real.sqrt_le_sqrt hf
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (hna f)] at he

end StripTruncation

end TetrominoDeposition.Cell
