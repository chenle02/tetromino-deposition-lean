/-
Le Chen. Exterior cancellation tested on physical clock paths. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFilmLift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Catalogue}
  [IsProbabilityMeasure μ]

lemma film_rows_indep {α : unitInterval} (hc : MarkedClocks α ρ frames flags) :
    iIndepFun wholeRow (ρ.map tape) := by
  rw [← record_tape]
  exact whole_push hc

lemma spliceRows_mp (ht : MeasurePreserving tape ρ μ) (hi : iIndepFun wholeRow μ)
    (S : Set ℤ) : MeasurePreserving (spliceRows S) (ρ.prod ρ) ρ := by
  refine ⟨spliceRows_meas S, tape_inj ?_⟩
  rw [Measure.map_map tape_meas (spliceRows_meas S), ht.map_eq]
  exact ((select_mp hi S).comp (ht.prod ht)).map_eq

/-- Transfer only a measurable test of the coordinates. -/
lemma film_test {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} {f : A → B} {p : B → Prop}
    (hf : MeasurePreserving f P Q) (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ x ∂P, p (f x)) : ∀ᵐ y ∂Q, p y := by
  rw [← hf.map_eq]
  exact (ae_map_iff hf.measurable.aemeasurable hp).mpr h

end Chord

end TetrominoDeposition.Cell
