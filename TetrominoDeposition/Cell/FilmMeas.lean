/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmJoin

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

def stitch (t : Time) (p : Film × Film) := attachFilm t p.1 p.2
def separate (t : Time) (f : Film) := (early t f, late t f)

lemma separate_meas (t : Time) : Measurable (separate t) :=
  (early_meas t).prodMk (late_meas t)

lemma stitch_meas (t : Time) : Measurable (stitch t) := by
  have a : Measurable (fun p : Film × Film => tape p.1) := tape_meas.comp measurable_fst
  have b : Measurable (fun p : Film × Film => tape p.2) := tape_meas.comp measurable_snd
  suffices h : Measurable (fun p : Film × Film => prependRecord t (tape p.1) (tape p.2)) from
    h.subtype_mk
  refine (Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (a.fst.eval.eval.add b.fst.eval.eval)).prodMk (Measurable.of_eval fun p => ?_)
  have e : Measurable (fun z : Marks × ℕ => z.1 (p.1,p.2-z.2)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (p.1,p.2-k)
  have m : Measurable (fun z : Film × Film => (tape z.1).1 p.1 t) := a.fst.eval.eval
  exact Measurable.ite (measurableSet_lt measurable_const m) a.snd.eval
    (e.comp (b.snd.prodMk m))

lemma attach_meas {f g : Ω → Film} (t : Time) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => attachFilm t (f ω) (g ω)) :=
  (stitch_meas t).comp (hf.prodMk hg)

end Chord

end TetrominoDeposition.Cell
