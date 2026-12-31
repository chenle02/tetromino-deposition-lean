/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ShiftedEnergy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem stripSquares : StripSquares.{v} := by
  intro α Ω _ P _ N M hc μ W L B Z _hw _hb hz h V D A
  have hm := record_meas (cell_inputs hc)
  have hp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow μ := whole_push hc
  have hs : StripInvariant μ W := strips_invariant hc W
  have hu := (row_mem hz h).integrable one_le_two
  have hv : Measurable V := stripAverage_meas W L hz
  have hb : ∀ᵐ x ∂μ, |V x| ≤ 2*B := stripAverage_bound hs L h
  exact ⟨hv,hb,stripAverage_integral hs L hu,stripAverage_sq hs L hz h,
    diff_stripAverage hi hs hz hu L,
    fun i => ⟨stripDiff_bound hi W hb i,shifted_energy hi hs hz h L i⟩,
    fun J => ⟨strip_bessel hi hv hb W J,finite_fourth hi hv hb W J⟩,
    strip_infinite hi hv hb W⟩

end TetrominoDeposition.Cell
