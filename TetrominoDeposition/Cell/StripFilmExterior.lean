/-
Le Chen. Exterior cancellation tested on physical clock paths. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFilmLaw
public import TetrominoDeposition.Cell.StripCancelExterior

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
  [IsProbabilityMeasure μ] {S : Set ℤ} {R : Catalogue → Counts × Bits}
  {m : Catalogue → ℝ} {T : Time} {F : ℤ → Set Time}

/-- Check both path hypotheses before pushing forward equality of the
floored avoiding score to the product of coordinate laws. -/
lemma film_avoid_same (ht : MeasurePreserving tape ρ μ) (hi : iIndepFun wholeRow μ)
    (hm : seesRows S m) (hx : ∀ᵐ f ∂ρ, good (R (tape f)).1 ∧ exactDepth (R (tape f)).1)
    (he : ∀ᵐ p ∂ρ.prod ρ,
      sameExterior T F (R (tape p.1)) (R (takeRows S (tape p.1) (tape p.2))))
    (B u : ℝ) (side : Bool) (c z q : ℝ) :
    let J := fun x => avoidRamp u side c z q (m x - B) (avoidBest T u F (R x))
    Measurable J → ∀ᵐ p ∂μ.prod μ, J (takeRows S p.1 p.2) = J p.1 := by
  intro J hj
  refine film_test (ht.prod ht)
    (measurableSet_eq_fun (hj.comp (select_meas S)) (hj.comp measurable_fst)) ?_
  have hp : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  filter_upwards [he, hp.quasiMeasurePreserving.ae hx,
    (spliceRows_mp ht hi S).quasiMeasurePreserving.ae hx] with p h ha hb
  rw [spliceRows_tape] at hb
  have hs := avoid_best_same ha.1 hb.1 h u
  change J (takeRows S (tape p.1) (tape p.2)) = J (tape p.1)
  dsimp only [J]
  rw [hm, ← hs]

end Chord

end TetrominoDeposition.Cell
