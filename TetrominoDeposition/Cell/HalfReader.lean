module

public import TetrominoDeposition.Cell.Mirror

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Read all three variable-time arguments from countably many tests. -/
def halfReader (a : Time) (z : Axis) : Axis :=
  (fun p t => CountingPath.path (z.1 p) (a+t) - CountingPath.path (z.1 p) a,
    fun p t => mirror a z.1 p t + CountingPath.path (z.2 p) (t-a))

lemma half_meas : Measurable (fun z : Time × Axis => halfReader z.1 z.2) := by
  unfold halfReader
  refine Measurable.prodMk (Measurable.of_eval fun p => Measurable.of_eval fun t => ?_)
    (Measurable.of_eval fun p => Measurable.of_eval fun t => ?_)
  · have m : Measurable (fun z : Time × Axis => z.2.1 p) := by fun_prop
    have n : Measurable (fun z : Time × Axis => z.1 + t) := by fun_prop
    exact (right_meas.comp (m.prodMk n)).sub (right_meas.comp (m.prodMk measurable_fst))
  · have m : Measurable (fun z : Time × Axis => z.2.2 p) := by fun_prop
    have n : Measurable (fun z : Time × Axis => t - z.1) := by fun_prop
    have v : Measurable (fun z : Time × Axis => (z.1,z.2.1)) := by fun_prop
    exact (mirror_meas.comp v).eval.eval.add (right_meas.comp (m.prodMk n))

lemma half_eq (a : Time) {z : Axis} (hx : ClockPaths z.1) (hy : ClockPaths z.2) :
    halfReader a z = moveForward a z := by
  apply Prod.ext
  · funext p t
    simp [halfReader,moveForward,restart,right_read (hx p).2.1 (hx p).2.2]
  · funext p t
    simp [halfReader,moveForward,mirror,open_read (hx p).1 (hx p).2.1,
      right_read (hy p).2.1 (hy p).2.2]

end TetrominoDeposition.Cell
