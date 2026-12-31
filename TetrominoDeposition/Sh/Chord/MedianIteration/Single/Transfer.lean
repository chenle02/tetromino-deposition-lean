/-
Le Chen. P:sh-chord A4b. Transfer the weighted strip estimate from records to films. The event
on the records can be smaller than the visit event. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Single.Average
public import TetrominoDeposition.Cell.StripCancelVisit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (takeRows pairing select_meas ramp_pull)

namespace Single

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
  {G D : Catalogue → ℝ} {B w : ℝ} {E : Set Catalogue} {S : Set ℤ}

/-- The weight is a scalar on this section. The two copies used for
the replacement have independent tape laws. -/
lemma transfer (ht : MeasurePreserving tape ρ μ)
    (hg : Measurable G) (hd : Measurable D) (he : MeasurableSet E)
    (hD : Integrable D μ)
    (L A : Film → ℝ) (H : Film × Film → ℝ)
    (hl : ∀ᵐ g ∂ρ, L g = w * (G (tape g) * D (tape g)))
    (hi : Integrable A ρ) (hB : 0 ≤ B)
    (ha : ∀ᵐ g ∂ρ, w * E.indicator (fun x => |D x|) (tape g) ≤ A g)
    (hh : ∀ p : Film × Film,
      H p = max (|G (tape p.1) - G (takeRows S (tape p.1) (tape p.2))| - B) 0)
    (bound : |w * pairing μ G D| ≤
      2*B*w * (∫ x in E, |D x| ∂μ) +
      8*B * ∫ p : Catalogue × Catalogue,
        max (|G p.1 - G (takeRows S p.1 p.2)| - B) 0 ∂μ.prod μ) :
    |∫ g, L g ∂ρ| ≤ 2*B * (∫ g, A g ∂ρ) + 8*B * ∫ p, H p ∂ρ.prod ρ := by
  let J := fun p : Catalogue × Catalogue => max (|G p.1 - G (takeRows S p.1 p.2)| - B) 0
  have hj : Measurable J := by
    have h := hg.comp (select_meas S)
    change Measurable (fun p : Catalogue × Catalogue => G (takeRows S p.1 p.2)) at h
    unfold J
    simp only [← Real.norm_eq_abs]
    exact ((((hg.comp measurable_fst).sub h).norm).sub measurable_const).max measurable_const
  have hm : Measurable (fun x => |D x|) := by fun_prop
  have eL : (∫ g, L g ∂ρ) = w * pairing μ G D := by
    rw [integral_congr_ae hl, integral_const_mul]
    exact congrArg (w * ·) (ramp_pull ht (hg.mul hd).aemeasurable).integral_eq
  have eA : w * (∫ x in E, |D x| ∂μ) ≤ ∫ g, A g ∂ρ := by
    rw [← integral_indicator he, ← (ramp_pull ht (hm.indicator he).aemeasurable).integral_eq,
      ← integral_const_mul]
    exact integral_mono_ae ((ht.integrable_comp_of_integrable
      (hD.abs.indicator he)).const_mul w) hi ha
  have eH : (∫ p, H p ∂ρ.prod ρ) = ∫ p, J p ∂μ.prod μ :=
    (integral_congr_ae (Eventually.of_forall hh)).trans
      (ramp_pull (ht.prod ht) hj.aemeasurable).integral_eq
  rw [eL, eH]
  rw [mul_assoc (2*B) w] at bound
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left eA (by positivity)) le_rfl)

end Single

end TetrominoDeposition.Sh.Link.Marked
