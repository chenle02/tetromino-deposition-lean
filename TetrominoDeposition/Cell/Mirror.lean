module

public import TetrominoDeposition.Cell.LeftReading

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The incoming prefix, in order of increasing distance from a. -/
def mirror (a : Time) (x : ClockField) : ClockField :=
  fun p t => openCount (x p) a - openCount (x p) (a - t)

lemma mirror_meas : Measurable (fun z : Time × ClockField => mirror z.1 z.2) := by
  refine Measurable.of_eval fun p => Measurable.of_eval fun t => ?_
  have m : Measurable (fun z : Time × ClockField => z.2 p) := measurable_snd.eval
  have n : Measurable (fun z : Time × ClockField => z.1 - t) := by fun_prop
  exact (open_meas.comp (m.prodMk measurable_fst)).sub (open_meas.comp (m.prodMk n))

lemma mirror_at (a : Time) : Measurable (mirror a) :=
  mirror_meas.comp (measurable_const.prodMk measurable_id)

lemma mirror_through (a : Time) (x : ClockField) :
    mirror a (through (fun _ => a) x) = mirror a x := by
  have e (p : Tag) (u : Time) (hu : u ≤ a) :
      openCount (through (fun _ => a) x p) u = openCount (x p) u := by
    unfold openCount
    refine iSup_congr fun i => ?_
    by_cases hi : CountingPath.d i < u
    · simp [through, min_eq_left (hi.le.trans hu)]
    · simp [hi]
  funext p t
  exact congrArg₂ (· - ·) (e p a le_rfl) (e p (a-t) tsub_le_self)

lemma mirror_path {x : ClockField} (hx : ClockPaths x) (a : Time) (p : Tag) :
    mirror a x p 0 = 0 ∧ Monotone (mirror a x p) := by
  constructor
  · simp [mirror]
  intro s t hst
  simp only [mirror,open_read (hx p).1 (hx p).2.1]
  exact Nat.sub_le_sub_left ((hx p).2.1.leftLim (tsub_le_tsub_left hst a)) _

end TetrominoDeposition.Cell
