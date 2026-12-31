/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmLaw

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

lemma roll_mp (hc : MarkedClocks α ρ frames flags) (k : ℤ) :
    MeasurePreserving (roll k) ρ ρ := by
  refine ⟨roll_meas k,tape_inj ?_⟩
  rw [Measure.map_map tape_meas (roll_meas k)]
  have h := (catalogue_input_shift (cell_inputs hc) (-k)).map_eq
  have e : tape ∘ roll k = fun f =>
      (shift (-k) (frames f),shiftMarks (-k) (marks (flags f))) := by
    funext f
    change (shift (-k) (tape f).1,shiftMarks (-k) (tape f).2) = _
    rw [tape_eq]
  rw [e,← record_tape]
  exact h

lemma roll_past (hc : MarkedClocks α ρ frames flags) (t : Time) (k : ℤ) :
    MeasurePreserving (roll k) (pastLaw ρ t) (pastLaw ρ t) := by
  apply mp_of_first (save_early ρ t) (roll_meas k)
  rw [show roll k ∘ early t = early t ∘ roll k from funext (roll_early t k)]
  exact (save_early ρ t).comp (roll_mp hc k)

lemma attach_mp (hc : MarkedClocks α ρ frames flags) (t : Time) :
    MeasurePreserving (stitch t) (ρ.prod ρ) ρ := by
  have h := (stitch_mp hc t).comp ((save_early ρ t).prod (MeasurePreserving.id ρ))
  have he : stitch t ∘ Prod.map (early t) id = stitch t :=
    funext fun p => attach_early t p.1 p.2
  rwa [he] at h

def turnEarly (t : Time) (k : ℤ) (f : Film) := attachFilm t (roll k f) (late t f)

lemma turn_mp (hc : MarkedClocks α ρ frames flags) (s : Time) (k : ℤ) :
    MeasurePreserving (turnEarly s k) ρ ρ := by
  have h := (stitch_mp hc s).comp (((roll_past hc s k).prod
    (MeasurePreserving.id ρ)).comp (split_film hc s))
  have he : stitch s ∘ (Prod.map (roll k) id ∘ separate s) = turnEarly s k := by
    funext f
    change attachFilm s (roll k (early s f)) (late s f) = _
    rw [roll_early,attach_early]
    rfl
  rwa [he] at h

end Chord

end TetrominoDeposition.Cell
