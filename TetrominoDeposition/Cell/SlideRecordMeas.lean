/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RowGrouping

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

lemma prepend_record_meas {X Y : Ω → Catalogue} (t : Time) (hx : Measurable X)
    (hy : Measurable Y) : Measurable (fun ω => prependRecord t (X ω) (Y ω)) := by
  refine (Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (hx.fst.eval.eval.add hy.fst.eval.eval)).prodMk (Measurable.of_eval fun p => ?_)
  have e : Measurable (fun z : Marks × ℕ => z.1 (p.1,p.2-z.2)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (p.1,p.2-k)
  have m : Measurable (fun ω => (X ω).1 p.1 t) := hx.fst.eval.eval
  exact Measurable.ite (measurableSet_lt measurable_const m) hx.snd.eval
    (e.comp (hy.snd.prodMk m))

lemma move_rows_meas (z : ℤ) : Measurable (moveRows z) :=
  (Measurable.of_eval fun _ => measurable_fst.eval).prodMk
    (Measurable.of_eval fun _ => measurable_snd.eval)

lemma slide_record_meas (t s : Time) (z : ℤ) :
    Measurable (slideRecord t s z) :=
  prepend_record_meas t measurable_id (prepend_record_meas s ((move_rows_meas z).comp (resume_meas t))
    (resume_meas (t+s)))

abbrev SlideList := List (Time × Time × ℤ)

lemma winds_meas (v : SlideList) : Measurable (windSlides v) := by
  induction v with
  | nil => exact measurable_id
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    exact ih.comp (slide_record_meas t s z)

end Chord

end TetrominoDeposition.Cell
