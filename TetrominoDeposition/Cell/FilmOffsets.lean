/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmLink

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

lemma roll_sum (k z : ℤ) (f : Film) : roll z (roll k f) = roll (z+k) f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    simp only [roll,shift]
    rw [show i + -z + -k = i + -(z+k) by omega]
  funext p
  simp only [roll,shiftMarks]
  rw [show p.1 + -z + -k = p.1 + -(z+k) by omega]

lemma roll_zero (f : Film) : roll 0 f = f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    simp [roll,shift]
  funext p
  simp [roll,shiftMarks]

lemma slide_zero (t s : Time) (f : Film) : slide t s 0 f = f := by
  rw [slide,turnEarly,roll_zero,attach_late,attach_late]

lemma slide_suffix (t s l : Time) (k : ℤ) (f : Film) :
    excerpt (t+s) l (slide t s k f) = excerpt (t+s) l f :=
  congrArg (early l) (slide_late _ _ _ _)

lemma shifted_middle {m : ℤ} (hf : readyFilm (slide t s k f))
    (h : crossed (excerpt t s (slide t s k f)) s x y w p) :
    crossed (early s (roll m (late t f))) s (x+(m-k)) (y+(m-k)) w p := by
  have hh := crossed.roll hf h (m-k)
  rw [slide_middle,roll_sum,sub_add_cancel,excerpt,roll_early] at hh
  exact hh

end Chord

end TetrominoDeposition.Cell
