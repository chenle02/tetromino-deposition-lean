module

public import TetrominoDeposition.Cell.AxisTarget
public import TetrominoDeposition.CountingPath.Paths

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

/-- Joint evaluation on càdlàg count paths via the right reader
of one clock. -/
lemma right_meas : Measurable (fun z : (Time → ℕ) × Time => CountingPath.path z.1 z.2) := by
  refine measurable_of_Iio fun n => ?_
  let S (j : ℕ) := {z : (Time → ℕ) × Time | z.2 < CountingPath.d j ∧ z.1 (CountingPath.d j) < n}
  have he : (fun z : (Time → ℕ) × Time => CountingPath.path z.1 z.2) ⁻¹' Iio n = ⋃ j, S j := by
    ext z
    constructor
    · intro h
      obtain ⟨j,hj,e⟩ := CountingPath.path_attained z.1 z.2
      exact mem_iUnion.mpr ⟨j,hj,e.trans_lt h⟩
    · intro h
      obtain ⟨j,hj,hx⟩ := mem_iUnion.mp h
      exact (CountingPath.path_le z.1 hj).trans_lt hx
  rw [he]
  exact MeasurableSet.iUnion fun j => (measurableSet_lt measurable_snd measurable_const).inter
    (measurableSet_lt measurable_fst.eval measurable_const)

lemma right_read {x : Time → ℕ} (hm : Monotone x) (hc : IsCadlag x) (t : Time) :
    CountingPath.path x t = x t := by
  apply le_antisymm
  · refine ge_of_tendsto (hc.1 t) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨j,hj,hju⟩ := CountingPath.sample_between (show t < u from hu)
    exact (CountingPath.path_le x hj).trans (hm hju.le)
  · obtain ⟨j,hj,e⟩ := CountingPath.path_attained x t
    exact (hm hj.le).trans_eq e

end TetrominoDeposition.Cell
