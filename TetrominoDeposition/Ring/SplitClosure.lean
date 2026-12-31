/-
Le Chen. The independent clocks and their full ordered marked stream. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitExists
public import TetrominoDeposition.Ring.SplitRanks
public import TetrominoDeposition.Ring.ColourLabels
public import TetrominoDeposition.Cell.StreamsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

theorem splitClocks.{u} : SplitClocks.{u} := by
  intro M _ θ μ _
  refine ⟨split_inputs_exist.{u} M θ μ,?_⟩
  intro S _ P _ N B U h K Y C
  obtain ⟨hm,hi,hd,hl,hr,hq⟩ := Cell.independentStreams.{u}.2 θ S P N B h.1
  refine ⟨fun p => hm (channel p),hi.precomp (channel_inj M),fun p => hd (channel p),
    fun p => hl (channel p),?_,fun t => ?_,choices_law h⟩
  · filter_upwards [hr] with ω hω
    exact ⟨hω.1,hω.2,fun i t hit e => ⟨colour_rings (i := i) hω.1 hit (B ω) e,
      colour_label (i := i) hω.1 hit (B ω) e (U ω)⟩⟩
  · filter_upwards [hq t] with ω hω i using (hω i).1

end TetrominoDeposition.Ring
