/-
Le Chen. Translating a clipped child inside a refreshed film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripClipMean
public import TetrominoDeposition.Cell.WindCommute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripClip

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {Z : Counts × Bits → ℝ} {C : Catalogue → ℝ}

lemma read_slide (a l : Time) (v : SlideList) (k : ℤ) (f : Film) :
    readChild a l v f (moveRows k (tape (windFilm v (late a f)))) =
      (frames (slide a l k f), flags (slide a l k f)) := by
  change readChild a l v f (tape (roll k (windFilm v (late a f)))) = _
  rw [readChild_tape, refreshChild, wind_roll, undo_wind, refresh, slide, turnEarly, late_add]

lemma average_eq (hc : MarkedClocks α ρ frames flags) (a l : Time) (v : SlideList)
    (W L : ℕ) (he : ∀ᵐ f ∂ρ, Z (frames f, flags f) = C (tape f)) :
    ∀ᵐ f ∂ρ, stripAverage W L (Z ∘ readChild a l v f) (tape (windFilm v (late a f))) =
      averageSlide C a l W L (tape f) := by
  have hall : ∀ᵐ f ∂ρ, ∀ k : ℤ, Z (frames (slide a l k f), flags (slide a l k f)) =
      C (tape (slide a l k f)) :=
    ae_all_iff.mpr fun k => (slide_mp hc a l k).quasiMeasurePreserving.ae he
  filter_upwards [hall] with f hf
  unfold stripAverage averageSlide
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comp_apply, read_slide, hf, slide_eq]

/-- Here both averages use Z itself. This comparison needs no law. -/
lemma average_refresh (a l : Time) (v : SlideList) (hv : endsBy v l)
    (W L : ℕ) (Z : Counts × Bits → ℝ) (f g : Film) :
    let X := refreshChild a l v f g
    stripAverage W L (Z ∘ readChild a l v X) (tape (windFilm v (late a X))) =
      stripAverage W L (Z ∘ readChild a l v f) (tape g) := by
  intro X
  unfold stripAverage
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let k := -(j*(W:ℤ))
  change Z (readChild a l v X (tape (roll k (windFilm v (late a X))))) =
    Z (readChild a l v f (tape (roll k g)))
  apply congrArg Z
  apply StripReadback.overwrite hv
  rw [← roll_early, ← roll_early, StripReadback.restart_prefix hv]

end StripClip

end TetrominoDeposition.Cell
