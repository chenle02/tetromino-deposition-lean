/-
Le Chen. Pulling the weighted covariance and the change of reader back to tapes. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Cell.StripTruncationEnergy
public import TetrominoDeposition.Cell.RetainedStripsClosure
public import TetrominoDeposition.Cell.StripIntegralTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripTruncation

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
  [IsProbabilityMeasure μ] {X : Film → Film → Film} {w G U : Film → ℝ}
  {A V : Catalogue → ℝ} {S : Set ℤ}

def term (G w U : Film → ℝ) (f : Film) := G f * (w * U) f

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
lemma read_pair (ht : MeasurePreserving tape ρ μ)
    (hg : Measurable A) (hv : Measurable V) (f : Film)
    (eg : ∀ g, G (X f g) = A (tape g))
    (ew : ∀ᵐ g ∂ρ, w (X f g) = w f)
    (ev : ∀ g, U (X f g) = V (tape g)) :
    fresh ρ X (term G w U) f = w f * pairing μ A V := by
  have he : ∀ᵐ g ∂ρ, term G w U (X f g) = w f * (A (tape g) * V (tape g)) := by
    filter_upwards [ew] with g h
    rw [term, Pi.mul_apply, h, eg, ev, mul_left_comm]
  rw [fresh, integral_congr_ae he, integral_const_mul]
  exact congrArg (w f * ·) (ramp_pull ht (hg.mul hv).aemeasurable).integral_eq

def change (X : Film → Film → Film) (S : Set ℤ) (G : Film → ℝ)
    (p : Film × Film × Film) := G (X p.1 p.2.1) - G (X p.1 (spliceRows S p.2))

lemma change_two (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hs : MeasurePreserving (spliceRows S) (ρ.prod ρ) ρ) (hg : MemLp G 2 ρ) :
    MemLp (change X S G) 2 (ρ.prod (ρ.prod ρ)) := by
  have hp : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi := hg.comp_measurePreserving hx
  exact (hi.comp_measurePreserving ((MeasurePreserving.id ρ).prod hp)).sub
    (hi.comp_measurePreserving ((MeasurePreserving.id ρ).prod hs))

omit [IsProbabilityMeasure μ] in
lemma read_change (ht : MeasurePreserving tape ρ μ) (hg : Measurable A)
    (S : Set ℤ) (f : Film) (eg : ∀ g, G (X f g) = A (tape g)) :
    (∫ p, change X S G (f,p) ^ 2 ∂ρ.prod ρ) =
      ∫ p : Catalogue × Catalogue, (A p.1 - A (takeRows S p.1 p.2)) ^ 2 ∂μ.prod μ := by
  have hm := ((hg.comp measurable_fst).sub (hg.comp (select_meas S))).pow_const (2:ℕ)
  simp only [change, eg, spliceRows_tape]
  exact (ramp_pull (ht.prod ht) hm.aemeasurable).integral_eq

end StripTruncation

end TetrominoDeposition.Cell
