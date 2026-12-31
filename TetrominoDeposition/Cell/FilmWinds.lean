/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SlideRecordMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

def windFilm : SlideList → Film → Film
  | [], f => f
  | (t,s,z)::v, f => windFilm v (slide t s z f)

lemma tape_wind (v : SlideList) (f : Film) :
    tape (windFilm v f) = windSlides v (tape f) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [windFilm,windSlides,ih,slide_eq]

lemma winds_mp (hc : MarkedClocks α ρ frames flags) (v : SlideList) :
    MeasurePreserving (windFilm v) ρ ρ := by
  induction v with
  | nil => exact MeasurePreserving.id _
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    exact ih.comp (slide_mp hc t s z)

lemma winds_record_mp {μ : Measure Catalogue} (hc : MarkedClocks α ρ frames flags)
    (ht : MeasurePreserving tape ρ μ) (v : SlideList) :
    MeasurePreserving (windSlides v) μ μ := by
  apply mp_of_first ht (winds_meas v)
  rw [show windSlides v ∘ tape = tape ∘ windFilm v from
    funext fun f => (tape_wind v f).symm]
  exact ht.comp (winds_mp hc v)

lemma winds_append (v u : SlideList) (f : Film) :
    windFilm (v ++ u) f = windFilm u (windFilm v f) := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    exact ih (slide t s z f)

end Chord

end TetrominoDeposition.Cell
