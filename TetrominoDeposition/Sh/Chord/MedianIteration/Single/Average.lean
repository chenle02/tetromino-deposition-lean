/-
Le Chen. P:sh-chord A4b. Integrate over the exterior and the independent films. The integrand
may involve the visit event of any selected optimizer. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.VisitsTarget
public import TetrominoDeposition.Cell.StripFilmLaw
public import TetrominoDeposition.Cell.LiftRamp

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell
open Cell.Chord (film_test ramp_pull)

namespace Single

variable {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {X : Film → Film → Film} {G D : Film → ℝ} {B : ℝ}

/-- Only the original-film integrand needs to be measurable. -/
lemma from_sections (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hd : Measurable D) (h : ∀ᵐ f ∂ρ, ∀ᵐ g ∂ρ, |D (X f g)| ≤ 4*B) :
    ∀ᵐ f ∂ρ, |D f| ≤ 4*B := by
  have hm : Measurable (fun x => |D x|) := by fun_prop
  refine film_test hx (measurableSet_le hm measurable_const) ?_
  exact (Measure.ae_prod_iff_ae_ae
    (p := fun p => |D (uncurry X p)| ≤ 4*B)
    (measurableSet_le (hm.comp hx.measurable) measurable_const)).mpr h

lemma average {L A : Film → ℝ} {H : Film × Film × Film → ℝ}
    (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hl : Integrable L ρ) (ha : Integrable A ρ)
    (hh : Integrable H (ρ.prod (ρ.prod ρ)))
    (h : ∀ᵐ f ∂ρ, |∫ g, L (X f g) ∂ρ| ≤
      2*B * (∫ g, A (X f g) ∂ρ) + 8*B * ∫ p, H (f,p) ∂ρ.prod ρ) :
    |∫ f, L f ∂ρ| ≤ 2*B * (∫ f, A f ∂ρ) + 8*B * ∫ p, H p ∂ρ.prod (ρ.prod ρ) := by
  have hL := hx.integrable_comp_of_integrable hl
  have hA := hx.integrable_comp_of_integrable ha
  rw [← (ramp_pull hx hl.aemeasurable).integral_eq,
    ← (ramp_pull hx ha.aemeasurable).integral_eq, integral_prod _ hL,
    integral_prod _ hA, integral_prod _ hh, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hA.integral_prod_left.const_mul _) (hh.integral_prod_left.const_mul _)]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hL.integral_prod_left.abs
    ((hA.integral_prod_left.const_mul _).add (hh.integral_prod_left.const_mul _)) h)

/-- The marginal laws of both children control the original and replaced scores. -/
lemma change_int {S : Set ℤ}
    (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hs : MeasurePreserving (spliceRows S) (ρ.prod ρ) ρ) (hg : Integrable G ρ) :
    Integrable (fun p : Film × Film × Film =>
      G (X p.1 p.2.1) - G (X p.1 (spliceRows S p.2))) (ρ.prod (ρ.prod ρ)) := by
  have hp : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi := hx.integrable_comp_of_integrable hg
  exact (((MeasurePreserving.id ρ).prod hp).integrable_comp_of_integrable hi).sub
    (((MeasurePreserving.id ρ).prod hs).integrable_comp_of_integrable hi)

end Single

end TetrominoDeposition.Sh.Link.Marked
