/-
Le Chen. Transfer of a strip estimate from tapes to films. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripIntegralAverage
public import TetrominoDeposition.Cell.StripSectionClosure
public import TetrominoDeposition.Cell.StripCancelIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripIntegral

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
  {G D : Catalogue → ℝ} {B w : ℝ} {E : Set Catalogue} {S : Set ℤ}

/-- The weight is a scalar on this section. The two copies used for
the replacement have independent tape laws. -/
lemma transfer (ht : MeasurePreserving tape ρ μ)
    (hg : Measurable G) (hd : Measurable D) (he : MeasurableSet E)
    (L A : Film → ℝ) (H : Film × Film → ℝ)
    (hl : ∀ᵐ g ∂ρ, L g = w * (G (tape g) * D (tape g)))
    (ha : ∀ᵐ g ∂ρ, A g = w * E.indicator (fun x => |D x|) (tape g))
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
  have eA : (∫ g, A g ∂ρ) = w * ∫ x in E, |D x| ∂μ := by
    rw [integral_congr_ae ha, integral_const_mul, ← integral_indicator he]
    exact congrArg (w * ·) (ramp_pull ht (hm.indicator he).aemeasurable).integral_eq
  have eH : (∫ p, H p ∂ρ.prod ρ) = ∫ p, J p ∂μ.prod μ :=
    (integral_congr_ae (Eventually.of_forall hh)).trans
      (ramp_pull (ht.prod ht) hj.aemeasurable).integral_eq
  rw [eL, eA, eH, ← mul_assoc (2*B) w]
  exact bound

end StripIntegral

end TetrominoDeposition.Cell
