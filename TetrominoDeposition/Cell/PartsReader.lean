module

public import TetrominoDeposition.Cell.MovingHalves
public import TetrominoDeposition.Cell.AxisReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma move_eq (a : Time) {x : Axis} (hx : ClockPaths x.1) (hy : ClockPaths x.2) :
    moveParts a x = halfReader a x := by
  rw [half_eq a hx hy]
  apply Prod.ext
  · rfl
  funext p t
  have he : a - min t a = a - t := by
    rcases le_total t a with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,tsub_self,tsub_eq_zero_of_le h]
  simp only [moveParts,cutParts,glue,mirror_through,mirror,he,moveForward,
    open_read (hx p).1 (hx p).2.1]

lemma half_law (h : MarkedClocks α P N B) (a : Time) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (halfReader a) (Q.prod Q) (Q.prod Q) := by
  have m := clocks_meas h
  have hm : Measurable (halfReader a) := half_meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm,Eq.trans ?_ (parts_law h a).map_eq⟩
  rw [Measure.map_prod_map P P m m,Measure.map_map hm (m.prodMap m),
    Measure.map_map (parts_law h a).measurable (m.prodMap m)]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clock_paths h),Measure.quasiMeasurePreserving_snd.ae (clock_paths h)]
    with z hz hw
  exact (move_eq a (x := (clocksOf N B z.1,clocksOf N B z.2)) hz hw).symm

end TetrominoDeposition.Cell
