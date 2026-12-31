/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def slide (t s : Time) (k : ℤ) (f : Film) :=
  attachFilm t f (turnEarly s k (late t f))

lemma slide_mp (hc : MarkedClocks α ρ frames flags) (t s : Time) (k : ℤ) :
    MeasurePreserving (slide t s k) ρ ρ := by
  have h := (stitch_mp hc t).comp (((MeasurePreserving.id _).prod
    (turn_mp hc s k)).comp (split_film hc t))
  have he : stitch t ∘ (Prod.map id (turnEarly s k) ∘ separate t) = slide t s k :=
    funext fun f => attach_early t f _
  rwa [he] at h

lemma slide_eq (t s : Time) (k : ℤ) (f : Film) :
    tape (slide t s k f) = slideRecord t s k (tape f) := by
  rw [slide,turnEarly,late_add]
  rfl

def excerpt (t s : Time) (f : Film) := early s (late t f)

lemma excerpt_eq (t s : Time) (f : Film) :
    tape (excerpt t s f) = clipRecord t s (tape f) := rfl

lemma slide_early (t s : Time) (k : ℤ) (f : Film) :
    early t (slide t s k f) = early t f := early_attach t f _

lemma slide_middle (t s : Time) (k : ℤ) (f : Film) :
    excerpt t s (slide t s k f) = roll k (excerpt t s f) := by
  rw [excerpt,slide,late_attach,turnEarly,early_attach,excerpt,roll_early]

lemma slide_late (t s : Time) (k : ℤ) (f : Film) :
    late (t+s) (slide t s k f) = late (t+s) f := by
  rw [← late_add,slide,late_attach,turnEarly,late_attach,late_add]

end Chord

end TetrominoDeposition.Cell
