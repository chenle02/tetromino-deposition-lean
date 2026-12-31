/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmSwap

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

lemma refresh_mp (hc : MarkedClocks α ρ frames flags) (t s : Time) :
    MeasurePreserving (fun p : Film × Film => refresh t s p.1 p.2) (ρ.prod ρ) ρ :=
  measurePreserving_fst.comp (swap_film_mp hc t s)

lemma refresh_early (t s : Time) (f g : Film) :
    early t (refresh t s f g) = early t f := early_attach t f _

lemma refresh_late (t s : Time) (f g : Film) :
    late (t+s) (refresh t s f g) = late (t+s) f := by
  rw [← late_add t s (refresh t s f g),refresh,late_attach,late_attach]

lemma refresh_middle (t s : Time) (f g : Film) :
    excerpt t s (refresh t s f g) = early s g := by
  rw [excerpt,refresh,late_attach,early_attach]

lemma refresh_inverse (t s : Time) (f g : Film) :
    refresh t s (refresh t s f g) (attachFilm s (late t f) (late s g)) = f := by
  rw [refresh,refresh_late,← attach_early t (refresh t s f g),refresh_early,
    ← attach_early s (attachFilm s _ _),early_attach,attach_early,attach_early,
    ← late_add,attach_late,attach_late]

end Chord

end TetrominoDeposition.Cell
