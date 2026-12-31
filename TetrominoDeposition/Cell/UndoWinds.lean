/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FilmWinds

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

lemma undo_cons (t s : Time) (z : ℤ) (v : SlideList) :
    undoSlides ((t,s,z)::v) = undoSlides v ++ [(t,s,-z)] := by
  simp [undoSlides]

lemma undo_wind (v : SlideList) (f : Film) :
    windFilm (undoSlides v) (windFilm v f) = f := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [undo_cons,winds_append]
    change slide t s (-z) (windFilm (undoSlides v) (windFilm v (slide t s z f))) = f
    rw [ih]
    exact slide_inverse t s z f

lemma wind_undo (v : SlideList) (f : Film) :
    windFilm v (windFilm (undoSlides v) f) = f := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [undo_cons,winds_append,windFilm,windFilm,windFilm]
    have h := slide_inverse t s (-z) (windFilm (undoSlides v) f)
    rw [neg_neg] at h
    rw [h,ih]

def endsBy (v : SlideList) (l : Time) :=
  ∀ a ∈ v, a.1+a.2.1 ≤ l

lemma wind_after {v : SlideList} (h : endsBy v l) (f : Film) :
    late l (windFilm v f) = late l f := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [windFilm,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    obtain ⟨u,rfl⟩ := exists_add_of_le
      (show t+s ≤ l from h (t,s,z) (by simp))
    rw [← late_add,slide_late,late_add]

end Chord

end TetrominoDeposition.Cell
